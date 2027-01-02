"""Check the local import tree, named source index and transitive axiom set."""
from pathlib import Path
from collections import defaultdict
import argparse
import csv
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from search import declarations, unmask

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ORIGINAL = {
    "CubicDamage", "D30Sharp", "G36Choice", "D31Totals", "G36Exchange", "G36MovingPair", "I10Fork",
    "BellLeg", "CubicCorner", "CubicCover", "CubicFrame", "CubicGrid", "CubicGrowth",
    "CubicSharp", "CubicSmall", "DeliveredCapacity",
    "G28Order", "G29Charges", "G30Recoil", "G31Receipts", "G32Depth",
    "G33Visits", "G34ClockGap", "G35Flow", "G35Reserve",
    "AgeBudget", "FourReadout", "ReturnMultiplicity", "ReplacementSharp", "AccessVolume", "AssemblyCost", "ChoiRows", "ClassCost", "Coherent",
    "ContactDistance", "Crossover", "Cyclic", "FiveWorkers", "FixedProbe",
    "Forbidden", "ForestProbe", "JunctionMoment", "Krylov", "LocalRepair",
    "Locality", "LogSeparation", "LoopBit", "Mirror", "MirrorLabels",
    "MovingSign", "OffsetVolume", "OneLag", "OneReturn", "OrderTest",
    "PathCharge", "Payload", "Pin", "PrivateSlots", "Probes",
    "ProgramCost", "ProgramOverlap", "RankReader", "Recoil", "RecordAddress",
    "Refusals", "RelayDial", "RelayPrice", "Retry", "Sockets",
    "SpectatorTest", "Switches", "TernaryDistance", "Traffic", "Triangles",
    "TwoCuts", "WorkerControls", "WorkerPrice", "WorkerRetry", "Workers",
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def inspect():
    paths = sorted((HERE / "Spacetime").glob("*.lean"))
    require(len(paths) > 0, "No modules")
    modules = {"Spacetime." + p.stem for p in paths}
    root = HERE / "Spacetime.lean"
    expected = "module\n\n" + "".join(f"public import {m}\n" for m in sorted(modules))
    require(root.read_text() == expected, "The import root and source tree disagree")
    with (HERE / "sources.tsv").open(encoding="utf-8", newline="") as f:
        sources = list(csv.DictReader(f, delimiter="\t"))
    require(all(re.fullmatch("[0-9a-f]{64}", r["original_sha256"]) for r in sources),
            "Invalid original digest")
    names = {r["module"] for r in sources}
    require(names == modules - {"Spacetime." + s for s in ORIGINAL}, "Missing module origin")
    seen = {}
    for row in sources:
        m = row["module"]
        require(seen.setdefault(m, row["original_sha256"]) == row["original_sha256"],
                f"Distinct inputs merged into {m}")
    require(len(set(seen.values())) == len(seen), "Repeated handoff source")
    for p in [*paths, root, HERE / "Audit.lean"]:
        lines = p.read_text().splitlines()
        require(lines[0] == "module" and len(lines) <= 10000, f"Header or size in {p}")
        for i, line in enumerate(unmask(lines), 1):
            if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|bv_decide|implemented_by)\b", line):
                raise SystemExit(f"Disallowed construct in {p.name}, line {i}")
    return paths, modules | {"Spacetime"}


def source_index(paths, rows):
    """Resolve source spellings in their module, never by a global suffix."""
    used = set()
    res = []
    for p in paths:
        m = "Spacetime." + p.stem
        for full, short, i, private, _ in declarations(p):
            if full not in rows[m]:
                hits = [n for n in rows[m] if n == short or n.endswith("." + short)]
                require(len(hits) == 1, f"Cannot resolve {m}.{full} on line {i}")
                full = hits[0]
            require((m, full) not in used, f"Duplicate {m}.{full}")
            used.add((m, full))
            hidden, deps = rows[m][full]
            require(hidden == private and set(deps) <= ALLOWED, f"Audit mismatch at {m}.{full}")
            res.append(["Spacetime", p.relative_to(ROOT).as_posix(), str(i), full,
                        "private" if private else "public", ",".join(sorted(deps)) or "none"])
    return res


def kernel_index(paths, raw):
    rows = defaultdict(dict)
    for line in raw.splitlines():
        mod, name, internal, deps = json.loads(line)
        require(set(deps) <= ALLOWED, f"Unexpected axiom at {name}")
        rows[mod][name] = (internal.startswith("_private."), deps)
    return source_index(paths, rows)


# LeanChecker is a command-line tool. Its non-module entry point is evaluated
# by Lean on stdin and is never imported by a proof. No user text becomes code.
REPLAY = r"""import LeanChecker

/-!
Run the same per-module kernel replay as leanchecker, one at a time.
The driver limits the lifetime of each process and verifies the complete
set of modules, including the import root. This file is a build tool.
-/
open Lean

#eval do
  initSearchPath (← findSysroot)
  let some batch ← IO.getEnv "SPACETIME_REPLAY"
    | throw <| IO.userError "Use check.py to supply the modules"
  let targets := (batch.splitOn " ").map String.toName
  if targets.contains `Spacetime then
    let sp ← searchPathRef.get
    for path in (← SearchPath.findAllWithExt sp "olean") do
      if let some m ← searchModuleNameOfFileName path sp then
        if (`Spacetime).isPrefixOf m then IO.println s!"found {m}"
  for m in targets do
    unless (`Spacetime).isPrefixOf m do
      throw <| IO.userError s!"Unexpected target {m}"
    replayFromImports m
    IO.println s!"replayed {m}"
"""


def run(*args, batch=None):
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    if batch:
        env["SPACETIME_REPLAY"] = " ".join(batch)
    proc = subprocess.run(args, cwd=HERE, env=env, stdout=subprocess.PIPE, text=True,
                          input=REPLAY if batch else None)
    if proc.returncode:
        raise SystemExit(f"{proc.stdout}Failed to run {args} (status {proc.returncode})")
    return proc.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", action="store_true", help="Check source locations without Lean")
    args = parser.parse_args()
    paths, modules = inspect()
    with (ROOT / "proofs.tsv").open(encoding="utf-8", newline="") as f:
        index = [r for r in csv.reader(f, delimiter="\t") if r[0] == "Spacetime"]
    rows = defaultdict(dict)
    for _, path, _, name, visibility, deps in index:
        rows["Spacetime." + Path(path).stem][name] = (
            visibility == "private", [] if deps == "none" else deps.split(","))
    require(source_index(paths, rows) == index, "Source and proof index disagree")
    print(f"Checked {len(paths)} source modules and {len(index)} named proofs", flush=True)
    if args.source:
        return
    require("version 4.37.1," in run("lake", "env", "lean", "--version"), "Use Lean 4.37.1")
    run("lake", "build", "Spacetime")
    raw = run("lake", "env", "lean", "--run", "Audit.lean")
    require(kernel_index(paths, raw) == index, "Transitive dependencies changed")
    print(f"Audited {len(raw.splitlines())} kernel theorems including generated helpers", flush=True)
    ordered = sorted(modules)
    replayed = set()
    for i in range(0, len(ordered), 12):
        batch = ordered[i:i+12]
        log = run("lake", "env", "lean", "--stdin", batch=batch)
        if "Spacetime" in batch:
            found = set(re.findall(r"^found (\S+)$", log, re.M))
            require(found == modules, f"Unexpected compiled module set {found ^ modules}")
        done = re.findall(r"^replayed (\S+)$", log, re.M)
        require(done == batch, f"Expected {batch} but replayed {done}")
        replayed.update(done)
        print(f"Replayed {len(replayed)}/{len(modules)} modules", flush=True)
    require(replayed == modules, f"Unexpected replay set {replayed ^ modules}")
    print(f"Kernel replay passed for {len(replayed)} modules including the import root")


if __name__ == "__main__":
    main()
