#!/usr/bin/env python3
"""Rebuild the walk modules, replay their proofs, and audit the named theorem index."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from search import declarations, unmask

MODULES = (
    "Indicator", "Projection", "CycleBound", "Packets",
    "UniformTable", "UniformCount", "Factorial", "Evolution",
    "Distance", "Alternating", "Tail", "Sharp",
    "WalkMass", "Comparison", "Separation", "QuantumShuffle",
)


def check_source():
    """Reconstruct the full certificate independently of Lean's inequality checks."""
    if {p.stem for p in HERE.glob("*.lean")} != set(MODULES):
        raise ValueError("Missing or unlisted Lean file")
    for name in MODULES:
        lines = (HERE / (name + ".lean")).read_text().splitlines()
        for i, line in enumerate(unmask(lines), 1):
            if re.search(r"\b(sorry|admit|axiom|native_decide|bv_decide|sorryAx|unsafe)\b", line):
                raise ValueError(f"{name}:{i}: disallowed construct")
    sums = [0, 10**9]
    for j in range(1, 1001):
        sums.append(sums[j] + (sums[j] - sums[max(0, j - 190)] + j - 1) // j)
    source = (HERE / "UniformTable.lean").read_text()
    blocks = re.findall(r"^  \| (\d+) => (0x[0-9a-f]+)$", source, re.M)
    expected = [(str(i // 32), hex(sum(c << (40 * j) for j, c in enumerate(sums[i:i+32]))))
                for i in range(0, len(sums), 32)]
    if blocks != expected or max(sums) >= 2**40 or sums[-1] - sums[-2] != 175095:
        raise ValueError("Uniform-shuffle certificate has changed")
    print("Reproduced the 1,000-card upper certificate", flush=True)


def rebuild(out):
    env = dict(os.environ, LEAN_PATH=out + os.pathsep + os.environ["LEAN_PATH"])
    env.setdefault("LEAN_NUM_THREADS", "2")

    def lean(*args):
        process = subprocess.run(["lean", *args], cwd=HERE, env=env, text=True, stdout=subprocess.PIPE)
        if process.returncode:
            print(process.stdout, file=sys.stderr)
            process.check_returncode()
        return process.stdout

    if "version 4.19.0," not in lean("--version"):
        raise ValueError("Use the toolchain in lean-toolchain")
    for name in MODULES:
        lean("-DwarningAsError=true", "-o", Path(out) / (name + ".olean"), name + ".lean")
        print("Checked", name, flush=True)
    output = lean("--run", "../Renewal/Footprint.lean", *MODULES)
    rows = [json.loads(line) for line in output.splitlines()]
    report = lean("--run", "../Renewal/Replay.lean", *MODULES).strip()
    if report != f"REPLAY {len(rows)} theorem declarations in {len(MODULES)} modules":
        raise ValueError(report)
    return index_rows(rows, report)


def index_rows(rows, report):
    result = []
    for module, name, _, used in rows:
        if set(used) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected dependency in {module}.{name}: {used}")
    for module in sorted(MODULES):
        src = HERE / (module + ".lean")
        for full, _, line, private, _ in declarations(src):
            hits = [used for mod, name, _, used in rows if mod == module and name == full]
            if len(hits) != 1:
                raise ValueError(f"No unique kernel name for {module}.{full}")
            result.append("\t".join(["QuantumWalk", "QuantumWalk/" + src.name, str(line), full,
                                    "private" if private else "public", ",".join(hits[0]) or "none"]))
    if {row[0] for row in rows} != set(MODULES):
        raise ValueError("Missing kernel module")
    print(f"{len(result)} named proofs · {report}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write-index", action="store_true", help="regenerate just the QuantumWalk rows")
    mode.add_argument("--source", action="store_true", help="source and certificate checks only")
    args = parser.parse_args()
    check_source()
    if args.source:
        return
    with tempfile.TemporaryDirectory() as out:
        rows = rebuild(out)
    index = ROOT / "proofs.tsv"
    previous = index.read_text().splitlines()
    lines = [r for r in previous if not r.startswith(("QuantumWalk\t", "Literature\t"))]
    lines += rows + [r for r in previous if r.startswith("Literature\t")]
    if args.write_index:
        index.write_text("\n".join(lines) + "\n")
    elif lines != previous:
        raise ValueError("Run QuantumWalk/check.py --write-index and review the changes")


if __name__ == "__main__":
    main()
