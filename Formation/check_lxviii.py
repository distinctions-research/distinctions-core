"""Reproduce the finite tests for While the Surface Forms without network access."""
import argparse
import csv
from difflib import unified_diff
import json
from math import isfinite
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SUITES = ("force", "hot", "extras", "barrier", "count", "during")
ROWS = {"traffic": 192, "scale": 24, "growth": 15, "phase": 16, "distances": 12, "strip": 9}


def catalog():
    """Cross-check data shapes and the exact strip data embedded in the notebook."""
    for name, count in ROWS.items():
        with (HERE / "numeric" / (name + ".csv")).open(encoding="utf-8", newline="") as f:
            head, *rows = csv.reader(f)
        if len(rows) != count or len(set(head)) != len(head) or head[0] != "N":
            raise ValueError(f"Wrong header or row count in {name}.csv")
        for n, row in enumerate(rows, 2):
            if len(row) != len(head) or any(not v for v in row):
                raise ValueError(f"Malformed {name}.csv row {n}")
            if not all(isfinite(float(x)) for k, x in zip(head, row) if k not in ("mode", "hLaw")):
                raise ValueError(f"Non-finite data in {name}.csv row {n}")
        if name == "strip":
            strip = [[float(x) for x in row] for row in rows]
    html = (HERE / "Recursion_LXVIII.html").read_text(encoding="utf-8")
    embedded = re.search(r"^const rows=(.*);$", html, re.M)
    if not embedded or json.loads(embedded.group(1)) != strip:
        raise ValueError("Embedded strip data differ from the CSV")
    print(f"Catalog checked {sum(ROWS.values())} rows and all {len(strip)} notebook entries", flush=True)


def run(name, *args):
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
               MKL_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    print("Running", name, *args, flush=True)
    proc = subprocess.run([sys.executable, "-B", name + ".py", *args],
                          cwd=HERE, env=env, stdout=subprocess.PIPE)
    sys.stdout.buffer.write(proc.stdout)
    sys.stdout.buffer.flush()
    proc.check_returncode()
    return proc.stdout


def compare(filename, actual):
    expected = (HERE / "numeric" / filename).read_bytes()
    if actual == expected:
        print(f"{filename} matched byte for byte", flush=True)
        return
    diff = unified_diff(expected.decode().splitlines(True), actual.decode().splitlines(True),
                        fromfile=filename, tofile="current run")
    sys.stderr.writelines(diff)
    raise SystemExit(f"{filename} differs. Check library and CPU versions if numerical assertions passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", action="store_true", help="only inspect the stored data with the standard library")
    parser.add_argument("--full", action="store_true", help="repeat all 268 numerical rows instead of 76")
    parser.add_argument("--lab", action="store_true", help="run the Playwright browser checks")
    parser.add_argument("--compare", action="store_true", help="also compare the selected test logs byte for byte")
    args = parser.parse_args()
    if args.catalog and (args.full or args.lab or args.compare):
        parser.error("--catalog is a standalone check")
    if not __debug__:
        parser.error("Run with Python assertions enabled")
    catalog()
    if args.catalog:
        return
    log = b"".join(run(suite) for suite in SUITES)
    if args.compare:
        compare("REPLAY.txt", log)
    numeric = run("numeric/verify_numeric", *(["--full"] if args.full else []))
    if args.compare:
        compare("FULL.txt" if args.full else "QUICK.txt", numeric)
    if args.lab:
        lab = run("test_lab")
        if args.compare:
            compare("BROWSER.txt", lab)
    print("Surface formation checks passed")


if __name__ == "__main__":
    main()
