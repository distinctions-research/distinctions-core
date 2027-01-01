"""Run the seven mathematical suites. Standard library, Python 3.10+."""
import subprocess
from pathlib import Path
import sys
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    home=Path(__file__).resolve().parent
    for name in ('trade2','trade2b','graph2','plane','stab2','geo2','geo2cycle'):
        print("\n"+name+".py",flush=True)
        subprocess.run([sys.executable,"-B",str(home/(name+".py"))],cwd=home,check=True)
    print("\nAll seven suites passed.")
