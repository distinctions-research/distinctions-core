"""Replay the interaction geometry experiments in a temporary directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CHECKS = (
    "core/maintenance.py",
    "core/signals.py",
    "core/geometry.py",
    "core/capture.py",
    "core/finite_inverse.py",
    "core/front.py",
    "speed/verify_speed.py",
    "dimension/reference_checks.py",
    "atlas/verify.py",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--labs", action="store_true",
                        help="also check the interactive lab with Node.js")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run Python with assertions enabled.")
    if args.labs and not shutil.which("node"):
        parser.error("The lab checks require Node.js.")

    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               MKL_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        files = CHECKS + (("core/lab.js", "Interaction_Lab.html") if args.labs else ())
        for name in files:
            target = work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)
        for name in CHECKS:
            script = work / name
            print(f"\n{name}", flush=True)
            subprocess.run([sys.executable, "-B", script.name], env=env,
                           cwd=script.parent, check=True)
        if args.labs:
            subprocess.run(["node", "core/lab.js"], cwd=work, env=env, check=True)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
