"""Rebuild the C++17 simulation. Default: small independent regression. --full: all rows."""
from pathlib import Path
import argparse, math, os, subprocess, tempfile
here = Path(__file__).resolve().parent
def run(full):
    rows = (here / 'results.txt').read_text().splitlines()[1:]
    with tempfile.TemporaryDirectory() as output:
        executable = Path(output) / 'scan'
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3", "-fopenmp",
                        str(here / "scan.cpp"), "-o", str(executable)], check=True)
        env = os.environ.copy()
        env.setdefault("OMP_NUM_THREADS","4")
        for i, row in enumerate(rows):
            n, lam, launch, cycles, time, p, j, count, degree = row.split()
            if not full and int(n)>64: continue
            if lam.startswith('0.523598'): lam=str(math.pi/6)
            args=[str(executable), n, lam, launch, cycles]
            if int(count) == int(n)*(int(n)-1):args.append('full')
            out=subprocess.check_output(args, text=True, env=env).split()
            if len(out)!=9 or out[:4]!=row.split()[:4] or out[-2:]!=[count,degree]:
                raise ValueError((i,out))
            if not all(math.isclose(float(x),float(y),rel_tol=2e-10,abs_tol=5e-10)
                       for x,y in zip(out[4:7],(time,p,j))):
                raise ValueError((row,out))
            print('PASS', *out[:7],flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    run(parser.parse_args().full)
