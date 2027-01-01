"""Reproduce finite checks for two Common World papers. See README.md."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from difflib import unified_diff
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
CASES = {
    "work": [
        *(f"core/{name}.py" for name in
          ("physical_ring", "service", "order", "envelope", "untagged", "period")),
        "confluence/tilt.py", "kin/replay.py", "confluence/replay.py", "dating/replay.py",
    ],
    "beginnings": [
        "core/meeting.cc", "core/population.cc",
        *(f"core/{name}.py" for name in ("cells", "capacity", "counts", "current", "delay")),
        "kin/replay.py", "confluence/replay.py", "dating/replay.py",
    ],
}


def verify_files():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, rel = line.split("  ", 1)
        path = ROOT / rel
        if not path.resolve().is_relative_to(ROOT) or sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source or expected transcript changed at {rel}")


def run(paper, case):
    src = ROOT / paper / case
    expected = src.with_name("results.txt") if src.stem == "replay" else src.with_suffix(".txt")
    env = dict(os.environ, PYTHONPATH=str(ROOT / "shared"), PYTHONOPTIMIZE="",
               PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1",
               MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
    with TemporaryDirectory() as temp:
        if src.suffix == ".cc":
            exe = Path(temp) / src.stem
            subprocess.run([env.get("CXX", "g++"), "-O3", "-std=c++17", src, "-o", exe],
                           cwd=temp, check=True, env=env)
            command = [exe]
        else:
            script = ROOT / "shared/cells.py" if case == "core/cells.py" else src
            command = [sys.executable, "-B", script]
        actual = subprocess.check_output(command, cwd=temp, env=env)
    reference = expected.read_bytes()
    if actual != reference:
        diff = unified_diff(reference.decode().splitlines(True), actual.decode().splitlines(True),
                            fromfile=expected.name, tofile="computed")
        raise ValueError("".join(diff)[:2500])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", choices=["all", *CASES], default="all")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without -O so assertions are checked.")
    verify_files()
    jobs = [(paper, case) for paper, cases in CASES.items()
            if args.paper in ("all", paper) for case in cases]
    if args.paper != "beginnings":
        subprocess.run([sys.executable, "-B", ROOT / "work/confluence/check_residual.py"],
                       check=True)
    if args.paper != "work":
        subprocess.run([sys.executable, "-B", ROOT / "beginnings/dating/check_residual.py"],
                       check=True)
    errors = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        work = {pool.submit(run, *job): "/".join(job) for job in jobs}
        for future in as_completed(work):
            name = work[future]
            if exc := future.exception():
                print(f"FAIL {name}\n{exc}", file=sys.stderr, flush=True)
                errors.append(name)
            else:
                print(f"PASS {name}", flush=True)
    if errors:
        raise SystemExit("Failed checks: " + ", ".join(sorted(errors)))
    print(f"All {len(jobs)} transcripts matched byte for byte.")


if __name__ == "__main__":
    main()
