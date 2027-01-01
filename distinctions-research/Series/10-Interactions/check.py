"""Run all finite checks in the companion archive."""
from pathlib import Path
import subprocess,sys

def run():
    root=Path(__file__).resolve().parent
    for name in ('probe6','four6','geometry6','stream6','transport6','sparse/path5','sparse/algebra5','sparse/row_checks'):
        script=root/(name+'.py')
        print('\n'+script.relative_to(root).as_posix(),flush=True)
        subprocess.run([sys.executable,'-E','-B',str(script)],cwd=script.parent,check=True)
    print('\nAll finite checks passed.')

if __name__=='__main__':run()
