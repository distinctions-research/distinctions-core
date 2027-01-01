"""Run all finite checks in a fresh Python interpreter or compiled executable."""
import os,sys,tempfile,subprocess
from pathlib import Path
root=Path(__file__).resolve().parent
def run(*args):
    subprocess.run(args,cwd=root,check=True)
if __name__=="__main__":
    if os.getenv("PYTHONOPTIMIZE") or not __debug__:raise RuntimeError("Use normal Python with assertions enabled.")
    for name in ("last_bit","sparse","mixtures","cost4","cycle4","mix4"):
        print("== "+name+".py ==",flush=True)
        run(sys.executable,'-B',name+'.py')
    with tempfile.TemporaryDirectory() as d:
        for name in ("pairs","mix4eight"):
            print("== "+name+".cpp ==",flush=True)
            exe=Path(d).absolute()/name
            run(os.environ.get("CXX","c++"),"-std=c++17","-O3",name+".cpp","-o",exe)
            run(exe)
    print("All finite checks passed.")
