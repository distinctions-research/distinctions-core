"""Run finite checks with assertions enabled. No network or external solver."""
from pathlib import Path
import sys,subprocess

def run():
    root=Path(__file__).resolve().parent
    for name in ('finding8','rounds8','partition8','queries8','collective8','readers8','bridge8','commitment8','boundary8','stability8','previous/precision7','previous/entropy7','previous/sparse/row_checks'):
        script=root/(name+'.py')
        print('\n'+script.relative_to(root).as_posix(),flush=True)
        subprocess.run([sys.executable,'-E','-B',str(script)],cwd=script.parent,check=True)
    print('\nAll checks passed.')

if __name__=='__main__':run()
