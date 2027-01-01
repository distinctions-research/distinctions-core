"""Run the six mathematical suites. Standard library, Python 3.10+."""
import subprocess
from pathlib import Path
import sys
if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    home=Path(__file__).resolve().parent
    for name in ('blocks','prediction','observation','tri3','stab3','geo3'):
        print("\n"+name+".py",flush=True)
        subprocess.run([sys.executable,"-B",str(home/(name+".py"))],cwd=home,check=True)
    print("\nAll six suites passed.")
