"""Run every mathematical check in this folder. Python 3.10 or newer."""
from pathlib import Path
import subprocess
import sys

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    base=Path(__file__).resolve().parent
    for filename in ("pricecheck","paddingcheck","ratecheck","stabcheck","geomcheck","productcheck"):
        print("\n### "+filename+".py",flush=True)
        subprocess.run([sys.executable,"-B",str(base/(filename+".py"))],check=True,cwd=base)
    print("\nAll six suites passed.")
