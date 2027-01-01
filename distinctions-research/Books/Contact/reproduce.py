"""Check integrity and rerun the finite experiments in a clean temporary directory."""
from pathlib import Path
import sys, os, subprocess, tempfile, shutil, hashlib
if not __debug__: raise SystemExit("Please enable assertions.")
root=Path(__file__).resolve().parent
for row in (root/"SHA256SUMS").read_text().splitlines():
    h,p=row.split("  ",1)
    if hashlib.sha256((root/p).read_bytes()).hexdigest()!=h:raise RuntimeError(p)
print("All file checksums verified.",flush=True)
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
env.pop("PYTHONOPTIMIZE",None)
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)/"replay"
    shutil.copytree(root,work)
    for name in ['core/six.py','core/seven.py','quantum/oneshot.py','core/access.py',
                 'core/pulse.py','core/costs.py','machines/machine.py','quantum/check.py','fields/check.py']:
        p=work/name
        print("\n"+name,flush=True)
        subprocess.run([sys.executable,'-B',p.name],env=env,cwd=p.parent,check=True)
    if shutil.which('node'):
        subprocess.run(['node','core/lab.js'],cwd=work,env=env,check=True)
    else:print("Skipping optional Node tests.")
print("Clean replay complete.")
