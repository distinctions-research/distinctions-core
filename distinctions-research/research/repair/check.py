"""Run the four repair checks, keeping the comparison table read-only."""
import os
from pathlib import Path
import subprocess
import sys


def main():
    here = Path(__file__).resolve().parent
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    for script in ("verify_learning.py", "probe_cost.py", "late_bit.py", "coherent.py"):
        print(script, flush=True)
        subprocess.run([sys.executable, "-B", script], cwd=here, env=env, check=True)
    print("All four repair checks passed.")


if __name__ == "__main__":
    main()
