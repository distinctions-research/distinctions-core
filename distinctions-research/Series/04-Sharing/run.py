"""Reproduce numerical checks with Python 3.10 or newer."""
from subprocess import run
from pathlib import Path
from sys import executable

base=Path(__file__).resolve().parent
for name,recorded in [('check.py','checks.txt'),('reference.py','reference.txt')]:
    print('Running',name,flush=True)
    done=run([executable,'-B',str(base/name)],cwd=base,text=True,capture_output=True)
    print(done.stdout,end='')
    if done.returncode:
        raise SystemExit(done.stderr or done.returncode)
    if done.stdout!=(base/recorded).read_text(encoding='utf8'):
        raise SystemExit('Result differs from '+recorded)
print('Every assertion passed. Both output files match.')
