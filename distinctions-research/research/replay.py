"""Replay the published examples and optionally typeset selected papers."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
PAPERS = {
    "history-receiver": "archive chain cone echo frequency pulse readout receiver",
    "front": "audit calibration channel limit stress work",
    "listener": "checks clock cycle exact onset orders renewal",
    "independence": "accounts interfaces interference repair thermal two_times",
    "dark-pulse": "bands check_ports finite_force frames pu2 seams traffic witness",
    "record-weight": "bridge check_launch listener price rotation supports weigh",
    "horizon": "channels check_internal checks lapse order weak work world",
}


def replay(name, work, output, figures_only):
    source = ROOT / name
    expected = {s + ".py" for s in PAPERS[name].split()} | {"figures.py"}
    if expected != {p.name for p in source.glob("*.py")}:
        raise SystemExit(f"Script inventory changed in {name}")
    for file in sorted(expected | {"paper.tex"}):
        shutil.copyfile(source / file, work / file)
    env = dict(os.environ, MPLBACKEND="Agg", OMP_NUM_THREADS="1",
               OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    env.pop("PYTHONOPTIMIZE", None)
    scripts = ["figures.py"] if figures_only else sorted(expected)
    for file in scripts:
        print(f"Running {name}/{file}", flush=True)
        subprocess.run([sys.executable, "-B", file], cwd=work, env=env, check=True)
    if output:
        target = output / (name + ".pdf")
        command = ["xelatex", "-no-shell-escape", "-interaction=nonstopmode",
                   "-halt-on-error", "paper.tex"]
        for _ in range(2):
            result = subprocess.run(command, cwd=work, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout.decode(errors="replace")[-2800:])
        with target.open("xb") as out, (work / "paper.pdf").open("rb") as pdf:
            shutil.copyfileobj(pdf, out)
        print(f"Wrote {target}", flush=True)
    return len(scripts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("papers", nargs="*", help="Names from " + ", ".join(PAPERS))
    parser.add_argument("--pdf", type=Path, metavar="DIRECTORY",
                        help="Also write a PDF for each selected paper")
    parser.add_argument("--figures-only", action="store_true",
                        help="Skip numerical checks and generate figures for the PDFs")
    args = parser.parse_args()
    names = list(dict.fromkeys(args.papers)) or list(PAPERS)
    if not set(names) <= PAPERS.keys():
        parser.error("Choose papers from " + ", ".join(PAPERS))
    if args.figures_only and not args.pdf:
        parser.error("--figures-only requires --pdf")
    if args.pdf:
        if not shutil.which("xelatex"):
            parser.error("Install XeLaTeX and Lato to build the papers")
        args.pdf.mkdir(parents=True, exist_ok=True)
        if any((args.pdf / (name + ".pdf")).exists() for name in names):
            parser.error("Use a directory without existing PDFs for the selected papers")
    count = 0
    for name in names:
        with TemporaryDirectory() as temp:
            count += replay(name, Path(temp), args.pdf, args.figures_only)
    print(f"Completed {count} scripts for {len(names)} papers")


if __name__ == "__main__":
    main()
