"""A smaller-memory independent replay for Distinctions (verification candidate).

From the ROOT of the extracted repo, on a Unix system with the pinned Lean
toolchain, Python 3.11+ and the dependencies installed, run

    python3 -B /path/to/Replay_Batches.py

Keep this file outside the checkout. The script builds the shared project
and checks the source graph and axiom audit. Each batch uses a new Lean
process. Within the process, the fresh kernel sees only upstream modules
before replay begins. Two environments can read the same immutable module
data. No new project declarations enter the fresh kernel by import.

The union of all replayed names must equal the compiled inventory exactly.
A dependency shared across batches can be checked more than once. The
root is an import-only file, checked for that property by check.py.
Use --plan to see the groups after the build and audit, without replaying.
"""
import argparse
from collections import Counter
import csv
from functools import cache
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

LEAN = r'''import Lean
import Lean.Replay

/-!
# Check stored project proofs in a fresh kernel environment

Read declarations by module of origin. Import only non-project
prerequisites into a second environment. Replay the project's safe
total declarations, then require every theorem to be present there.
The trusted base still includes Lean and the upstream dependencies.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules (args.toArray.map fun s => {module := s.toName}) {}
  let mut prerequisites : NameSet := {}
  let mut batches : Array (Std.HashMap Name ConstantInfo) := #[]
  let mut proofs : NameSet := {}
  let mut modules := 0
  -- Both environments can read the same immutable upstream module data.
  -- Reopening mapped files at occupied addresses can force a second copy.
  let mut upstream : ImportState := {}
  let header := full.header
  unless header.moduleNames.size == header.moduleData.size &&
      header.moduleData.size == header.regions.size do
    throw <| IO.userError "Incomplete import metadata"
  for mod in header.moduleNames, data in header.moduleData, region in header.regions do
    unless (`Distinctions).isPrefixOf mod do
      for imp in data.imports do
        if !imp.runtimeOnly && !upstream.moduleNameSet.contains imp.module then
          throw <| IO.userError s!"Missing upstream import {imp.module} of {mod}"
      upstream := { upstream with
        moduleNameSet := upstream.moduleNameSet.insert mod
        moduleNames := upstream.moduleNames.push mod
        moduleData := upstream.moduleData.push data
        regions := upstream.regions.push region }
      continue
    modules := modules + 1
    for imp in data.imports do
      unless imp.runtimeOnly || (`Distinctions).isPrefixOf imp.module do
        prerequisites := prerequisites.insert imp.module
    let mut localDecls : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      let some idx := full.getModuleIdxFor? c.name | continue
      unless full.header.moduleNames[idx.toNat]! == mod do continue
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw <| IO.userError s!"Skipped theorem {c.name}"
        continue
      if let .axiomInfo _ := c then throw <| IO.userError s!"Project axiom {c.name}"
      if let .thmInfo _ := c then proofs := proofs.insert c.name
      localDecls := localDecls.insert c.name c
    batches := batches.push localDecls
  let deps := prerequisites.toList.toArray.map fun n => ({module := n} : Import)
  for dep in deps do
    unless upstream.moduleNameSet.contains dep.module do
      throw <| IO.userError s!"Missing prerequisite {dep.module}"
  let base ← finalizeImport upstream deps {} (leakEnv := false) (loadExts := false)
  for mod in base.header.moduleNames do
    if (`Distinctions).isPrefixOf mod then throw <| IO.userError s!"Project import leaked {mod}"
  if proofs.isEmpty then throw <| IO.userError "Empty theorem set"
  for n in proofs do
    if base.contains n then throw <| IO.userError s!"Theorem already present {n}"
  -- Preserve the checked kernel state across imports. The elaborator's
  -- index strips private module prefixes and must be fresh per module.
  let mut out := base
  for batch in batches, i in [0:batches.size] do
    if i % 5 == 0 then IO.eprintln s!"Replaying module {i+1} of {batches.size}"
    let checked ← out.replay batch
    out := Environment.ofKernelEnv checked.toKernelEnv
  for n in proofs do
    unless (out.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing replayed theorem {n}"
  for mod in full.header.moduleNames do
    if (`Distinctions).isPrefixOf mod then IO.println (Json.compress (toJson mod.toString))
  for name in proofs do IO.println (Json.compress (toJson name.toString))
  IO.println s!"REPLAY {proofs.toList.length} theorem declarations in {modules} modules"
'''


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def plan(graph, theorem_count, limit):
    """Pack overlapping import closures together in a deterministic order."""
    @cache
    def closure(name):
        return {name}.union(*(closure(dep) for dep in graph[name]))

    def weight(names):
        return sum(theorem_count[x] for x in names)

    todo = set(graph["Distinctions"])
    while todo:
        roots, modules = [], set()
        while todo:
            best = min(todo, key=lambda n: (-weight(closure(n) & modules),
                                            -weight(closure(n)), n))
            if roots and weight(modules | closure(best)) > limit:
                break
            roots.append(best)
            modules.update(closure(best))
            todo.remove(best)
        yield roots, modules


def check_group(stdout, modules, expected):
    lines = stdout.splitlines()
    size = len(modules)
    require(len(lines) == size + len(expected) + 1, "Unexpected number of output records")
    require(set(map(json.loads, lines[:size])) == modules, "Module inventory differs")
    require(set(map(json.loads, lines[size:-1])) == expected, "Kernel theorem inventory differs")
    require(lines[-1] == f"REPLAY {len(expected)} theorem declarations in {size} modules",
            "Unexpected replay summary")


def check_library(base):
    lib = base / 'distinctions-lean'
    require((lib / 'check.py').is_file(), 'Run from the Distinctions repository root.')
    python = [sys.executable, '-B']
    subprocess.run([*python, 'check.py', '--sources-only'], cwd=lib, check=True)
    subprocess.run(['lake', '--wfail', 'build'], cwd=lib, check=True)
    subprocess.run([*python, 'tools/index_lean.py', '--check'], cwd=base, check=True)
    audit = subprocess.check_output(['lake','env','lean','Audit.lean'], cwd=lib, text=True)
    kernel = subprocess.check_output(
        ['lake','env','lean','--run','../tools/LeanProofs.lean'], cwd=lib, text=True)
    subprocess.run([*python, 'tools/index_lean.py', '--kernel', '--check'],
                   cwd=base, input=kernel, text=True, check=True)
    inventory = {}
    for line in kernel.splitlines():
        module, _, name, _ = json.loads(line)
        require(name not in inventory, f'Duplicate kernel name {name}')
        inventory[name] = module
    counts = Counter(inventory.values())
    require(inventory and not counts['Distinctions'], 'Expected an import-only root')
    require(audit.splitlines() == [f'{name} {counts[name]}' for name in sorted(counts)] +
            [f'PASS {len(inventory)} theorem declarations including auxiliaries'],
            'Axiom audit and compiler inventory disagree')
    with (base/'maps/lean/modules.tsv').open(encoding='utf-8') as f:
        graph = {r['module']: r['imports'].split() for r in csv.DictReader(f, delimiter='\t')}
    return lib, inventory, counts, graph


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--plan', action='store_true')
    parser.add_argument('--limit', type=int, default=3000,
                        help='soft limit on kernel theorem count per group')
    args = parser.parse_args()
    require(args.limit > 0, 'Use a positive limit')
    os.environ.setdefault('LEAN_NUM_THREADS', '1')
    lib, inventory, counts, graph = check_library(Path.cwd())
    batches = list(plan(graph, counts, args.limit))
    require(set().union(*(mods for _,mods in batches)) == set(graph) - {'Distinctions'},
            'The groups do not cover the project')
    seen = set()
    with TemporaryDirectory() as tmp:
        checker = Path(tmp).resolve() / 'ReplayGroup.lean'
        checker.write_text(LEAN, encoding='utf-8')
        for i, (roots, modules) in enumerate(batches, 1):
            expected = {name for name, mod in inventory.items() if mod in modules}
            print(f'{i}/{len(batches)} · {len(modules)} modules · {len(expected)} proofs', flush=True)
            if args.plan:
                continue
            data = subprocess.check_output(['lake','env','lean','--run',str(checker),*roots],
                                           cwd=lib, text=True)
            check_group(data, modules, expected)
            seen.update(expected)
    if args.plan:
        print('Plan only. No proofs replayed.')
        return
    require(seen == inventory.keys(), 'Coverage mismatch')
    print(f'PASS · {len(seen)} unique kernel theorems · {len(graph)-1} source modules')


if __name__ == '__main__':
    main()
