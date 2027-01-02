"""Integrity, index coverage and independent examples. For kernel replay see README."""
from collections import Counter
from pathlib import Path
import hashlib
import csv
import re
from urllib.parse import unquote, urlsplit
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise SystemExit(message)


def inventory(folder):
    rel = folder / "SHA256SUMS"
    seen = set()
    for line in rel.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        f = folder / name
        require(f.resolve().is_relative_to(folder) and not f.is_symlink(), name)
        require(f.is_file() and f not in seen, f"Missing or repeated file {name}")
        require(hashlib.sha256(f.read_bytes()).hexdigest() == digest, f"Changed {name}")
        seen.add(f)
    return seen


def table(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")


def run(script, *args):
    return subprocess.check_output([sys.executable, "-B", script, *args], cwd=ROOT)


def main():
    require(__debug__, "Use Python with assertions enabled")
    seen = inventory(ROOT)
    for d in ["Renewal", "Collision", "distinctions-research", "Papers/WorkReplay"]:
        require(inventory(ROOT / d) <= seen, f"Inventory drift in {d}")
    trees = set()
    for p in ROOT.rglob("*"):
        if p.is_file() and p.name != ".DS_Store" and not {".git", ".lake", ".venv", "__pycache__", ".pytest_cache"}.intersection(p.relative_to(ROOT).parts):
            trees.add(p)
    require(trees == seen | {ROOT / "SHA256SUMS"}, "Unexpected files in the extracted edition")
    print(f"Verified {len(seen)} files and four nested inventories", flush=True)
    records = list(table("Papers/index.tsv"))
    paths = {ROOT / "Papers" / row["text_file"] for row in records}
    require(len(records) == len(paths) == 70 and paths == {p for p in (ROOT / "Papers").rglob("*.txt") if "WorkReplay" not in p.parts},
            "Paper index mismatch")
    links = 0
    for f in sorted(seen):
        if f.relative_to(ROOT).parts[0] == "distinctions-research":
            continue  # the original edition has its own link checker
        if f.suffix != ".md" and f != ROOT / "llms.txt":
            continue
        doc = re.sub(r"(?ms)^\$\$\s*$.*?^\$\$\s*$", "", f.read_text(encoding="utf-8"))
        for link in re.findall(r"\[[^]\n]*\]\(([^)\n]+)\)", doc):
            ref = urlsplit(link)
            if ref.scheme in ("http", "https"):
                continue
            target = (f.parent / unquote(ref.path)).resolve() if ref.path else f
            require(target in seen, f"Broken reference {f.name}: {link}")
            if re.fullmatch(r"L\d+", ref.fragment):
                require(1 <= int(ref.fragment[1:]) <= len(target.read_bytes().splitlines()), link)
            links += 1
    print(f"Verified {links} local Markdown references outside the original edition", flush=True)
    for row in records:
        body = (ROOT / "Papers" / row["text_file"]).read_text(encoding="utf-8").splitlines()[3:]
        require(sum(len(s.split()) for s in body) == int(row["body_words"]), row["title"])
    counts = Counter()
    lines = {}
    positions = set()
    for r in table("proofs.tsv"):
        p = ROOT / r["file"]
        require(p in seen and p.suffix == ".lean", str(p))
        i = int(r["line"])
        if p not in lines:
            lines[p] = p.read_text(encoding="utf-8").split("\n")
        require(0 < i <= len(lines[p]), f"Invalid location {p}:{i}")
        short = r["declaration"].rsplit(".", 1)[-1]
        require(short in lines[p][i-1], f"Declaration mismatch at {p}:{i}")
        key = (r["file"], i, r["declaration"])
        require(key not in positions, f"Duplicate entry {key}")
        positions.add(key)
        counts[r["project"]] += 1
    require(sum(counts.values()) == 15586 and counts["Spacetime"] == 4608 and counts["QuantumWalk"] == 140 and counts["Literature"] == 321 and counts["Renewal"] == 2709 and counts["Formation"] == 15 and counts["Collision"] == 133,
            str(counts))
    print(f"Verified {len(paths)} paper paths and {len(positions)} proof locations", flush=True)
    require(run("Renewal/gate_check.py") == (ROOT / "Renewal/GATE.txt").read_bytes(), "Gate replay")
    run("Renewal/check.py", "--examples")
    run("Collision/check.py", "--examples")
    run("distinctions-research/tools/flagships.py")
    run("Formation/check_lxviii.py", "--catalog")
    run("Formation/Selection/check.py")
    run("QuantumWalk/check.py", "--source")
    run("Literature/check.py", "--source")
    run("Literature/examples.py")
    run("Spacetime/check.py", "--source")
    run("Spacetime/worker_check.py")
    run("Spacetime/probe_check.py")
    run("Spacetime/krylov_check.py")
    run("Spacetime/cross_checks.py")
    run("Spacetime/traffic_check.py")
    run("Spacetime/finite_models.py")
    run("Spacetime/check_claims.py")
    run("Spacetime/gravity_check.py")
    run("Spacetime/cubic_check.py")
    run("Spacetime/Manuscripts/D28/three.py")
    run("Spacetime/fork_check.py")
    run("test_search.py")
    print(run("check_turnover.py").decode().strip())
    print("PASS · exact examples, flagship controls and discovery. Lean replay is separate.")


if __name__ == "__main__":
    main()
