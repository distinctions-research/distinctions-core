module

public import Lean
public import Lean.Replay

@[expose] public section

/-!
# Check stored project proofs in a fresh kernel environment

Read declarations by module of origin. Import only non-project
prerequisites into a second environment. Replay the project's safe
total declarations, then require every theorem to be present there.
The trusted base still includes Lean and the upstream dependencies.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Distinctions}] {}
  let mut prerequisites : NameSet := {}
  let mut batches : Array (Std.HashMap Name ConstantInfo) := #[]
  let mut proofs : NameSet := {}
  let mut modules := 0
  for mod in full.header.moduleNames, data in full.header.moduleData do
    unless (`Distinctions).isPrefixOf mod do continue
    modules := modules + 1
    for imp in data.imports do
      unless (`Distinctions).isPrefixOf imp.module do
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
  let base ← importModules deps {}
  for mod in base.header.moduleNames do
    if (`Distinctions).isPrefixOf mod then throw <| IO.userError s!"Project import leaked {mod}"
  if proofs.isEmpty then throw <| IO.userError "Empty theorem set"
  for n in proofs do
    if base.contains n then throw <| IO.userError s!"Theorem already present {n}"
  -- Preserve the checked kernel state across imports. The elaborator's
  -- index strips private module prefixes and must be fresh per module.
  let mut out := base
  for batch in batches do
    let checked ← out.replay batch
    out := Environment.ofKernelEnv checked.toKernelEnv
  for n in proofs do
    unless (out.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing replayed theorem {n}"
  IO.println s!"REPLAY {proofs.toList.length} theorem declarations in {modules} modules including the root"
