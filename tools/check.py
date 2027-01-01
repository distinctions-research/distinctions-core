"""Fast checks for this tree. Run lake comparator separately in each project."""
from pathlib import Path
import json
import re
import sys
import yaml
from port import lean_files

ROOT = Path(__file__).resolve().parents[1]
PROJECTS = ("Renewal", "Literature", "QuantumWalk", "distinctions-research/Planar/Lean", "BaranyKalai")
PIN = "leanprover/lean4:v4.37.1"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]


def require(ok, path, explanation):
    if not ok:
        sys.exit(f"{path}: {explanation}")


def module_prefix(folder):
    # Bai's upstream package already provides top-level Challenge and Solution.
    return "BK" if folder.name == "BaranyKalai" else ""


def check_entry(folder):
    prefix = module_prefix(folder)
    challenge = folder / f"{prefix}Challenge.lean"
    body = challenge.read_text(encoding="utf-8")
    config = json.loads((folder / "comparator.json").read_text())
    meta = yaml.safe_load((folder / "formalization.yaml").read_text())
    require(config["challenge_module"] == prefix + "Challenge" and
            config["solution_module"] == prefix + "Solution",
            folder, "wrong challenge or solution module")
    require((folder / f"{prefix}Solution.lean").is_file(), folder, "missing solution")
    require("external_kernels" not in config, folder, "remove external_kernels from the submission")
    require(config["permitted_axioms"] == meta["status"]["axioms"] == AXIOMS,
            folder, "unexpected axiom policy")
    require(meta["project"]["license"] == "MIT" and meta["version"] == "v0.4",
            folder, "check the license and metadata version")
    require(len(body.splitlines()) <= 1000 and len(body.encode()) <= 100 * 1024,
            challenge, "oversize challenge")
    imports = re.findall(r"^(?:public )?import (\S+)", body, re.M)
    require(imports and all(m.split(".")[0] in {"Init", "Std", "Lean", "Mathlib"} for m in imports),
            challenge, "unexpected import")
    names = config["theorem_names"]
    require(names and len(names) == len(set(names)) and
            names == [x["lean"] for x in meta["alignment"]["statements"]],
            folder, "theorem list and alignment disagree")
    require([n.rsplit(".", 1)[-1] for n in names] ==
            re.findall(r"^theorem (\w+)", body, re.M) and
            len(re.findall(r"\bsorry\b", body)) == len(names),
            challenge, "keep one hole for each selected theorem, in config order")
    require((folder / "lean-toolchain").read_text().strip() == PIN,
            folder, "unexpected Lean toolchain")
    manifest = json.loads((folder / "lake-manifest.json").read_text())
    for dep in manifest["packages"]:
        if dep["type"] == "path":
            target = folder / dep["dir"]
            require(folder.name == "BaranyKalai" and
                    target.resolve() == ROOT / "distinctions-research/distinctions-lean" and
                    (target / "lake-manifest.json").is_file(),
                    folder, "unexpected local proof dependency")
            continue
        require(dep["type"] == "git" and re.fullmatch("[0-9a-f]{40}", dep["rev"]),
                folder, "expected a pinned Git revision")
    print(f"{folder.relative_to(ROOT)} — {len(names)} theorem(s), {len(body.splitlines())} lines, {len(body.encode())} bytes")
    return len(names)


def main():
    folders = [ROOT / p for p in PROJECTS]
    challenges = {p / f"{module_prefix(p)}Challenge.lean" for p in folders}
    sources = list(lean_files(ROOT))
    for path in sources:
        body = path.read_text(encoding="utf-8")
        require(body.startswith("module\n"), path, "missing module header")
        require(len(body.splitlines()) <= 10000, path, "more than 10,000 lines")
        require(not re.search(r"\b(?:admit|native_decide|Lean\.ofReduceBool)\b", body),
                path, "review proof shortcut")
        if path not in challenges:
            require(not re.search(r"\bsorry\b|^axiom\b", body, re.M), path, "review proof gap or axiom")
    count = sum(check_entry(p) for p in folders)
    print(f"{len(sources)} Lean files, {len(folders)} entries, {count} compared theorems")


if __name__ == "__main__":
    main()
