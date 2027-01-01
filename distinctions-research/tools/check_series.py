"""Run the local calculations that accompany the twelve numbered releases."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1] / 'Series'

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('release',type=int,nargs='*',help='Numbers 1 to 12, default all')
    parser.add_argument('--labs',action='store_true',help='Run interactive calculations with Node as well')
    args=parser.parse_args()
    if any(i not in range(1,13) for i in args.release):
        parser.error("Choose releases between 1 and 12.")
    for number in args.release or range(1,13):
        folder,=ROOT.glob(f'{number:02}-*')
        print(f'Checking {folder.name}',flush=True)
        scripts={1:['audit/finite.py','audit/derive.py'],3:['run.py'],4:['run.py']}.get(number,['check.py'])
        for script in scripts:
            subprocess.run([sys.executable,'-B',script],cwd=folder,check=True)
        if args.labs:
            for script in sorted(folder.glob('*.cjs')):
                subprocess.run(['node',script.name],cwd=folder,check=True)
    print("All requested checks passed.")

if __name__=='__main__':
    main()
