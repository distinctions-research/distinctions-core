"""Verify the packet and run the finite examples in a temporary directory."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
EXPERIMENTS = (
    "passive.py",
    "ellipse.py",
    "latch.py",
    "guards.py",
    "orders.py",
    "cut_budget.py",
    "recoil.py",
    "capture.py",
    "controller.py",
    "standards.py",
    "statistics_test.py",
    "fit.py",
)


def copy_verified(destination):
    """Copy only the flat files listed in the manifest, checking their bytes."""
    seen = set()
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = row.split("  ", 1)
        source = ROOT / name
        if (Path(name).name != name or name in seen or source.is_symlink()
                or not source.is_file()):
            raise ValueError(f"Invalid manifest entry {name!r}")
        data = source.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch for {name}")
        (destination / name).write_bytes(data)
        seen.add(name)
    required = set(EXPERIMENTS) | {"reproduce.py", "lab_test.js", "Internal_Standard_Lab.html"}
    if missing := required - seen:
        raise ValueError(f"Missing manifest entries {sorted(missing)}")
    print(f"Verified {len(seen)} files.", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        copy_verified(work)
        for name in EXPERIMENTS:
            print(f"\n{name}", flush=True)
            subprocess.run([sys.executable, "-B", name], cwd=work, env=env, check=True)
        if node := shutil.which("node"):
            subprocess.run([node, "lab_test.js"], cwd=work, env=env, check=True)
        else:
            print("Node.js unavailable. Skipped optional lab checks.")
    print("All requested checks completed.")


if __name__ == "__main__":
    main()
