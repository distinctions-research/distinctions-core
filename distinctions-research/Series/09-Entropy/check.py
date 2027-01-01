"""Reproduce the numerical checks using only standard Python."""
import subprocess,sys
from pathlib import Path
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions.")
    base=Path(__file__).resolve().parent
    for script in ("composition5","path5","algebra5","row_checks"):
        print("== "+script+".py ==",flush=True)
        subprocess.run([sys.executable,"-E","-B",script+".py"],cwd=base,check=True)
