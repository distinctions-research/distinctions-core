"""Run finite checks with assertions enabled. No network or external solver."""
from pathlib import Path
import sys,subprocess

def run():
    root=Path(__file__).resolve().parent
    for name in ('precision7','trees7','memory7','entropy7','sparse7','sparse/row_checks'):
        script=root/(name+'.py')
        print('\n'+script.relative_to(root).as_posix(),flush=True)
        subprocess.run([sys.executable,'-E','-B',str(script)],cwd=script.parent,check=True)
    print('\nAll checks passed.')

if __name__=='__main__':run()
