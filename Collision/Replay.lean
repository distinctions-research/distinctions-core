import Lean
import Lean.Replay

/-!
# Check stored project proofs in a fresh kernel environment

Read declarations by module of origin. Import only non-project
prerequisites into a second environment. Replay the project's safe
total declarations, then require every theorem to be present there.
The trusted base still includes Lean and the upstream dependencies.
-/

open Lean

def isLocal (m : Name) := #[`Collision, `CollisionCones, `CollisionFold, `CollisionReadout, `CollisionWave, `CollisionScatter, `CollisionAmplify, `CollisionArms, `CollisionPrice, `CollisionBulk, `CollisionEdge, `CollisionEcho].contains m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Collision}, {module := `CollisionScatter}, {module := `CollisionPrice}, {module := `CollisionEdge}, {module := `CollisionEcho}] {}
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
    unless isLocal mod do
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
      unless imp.runtimeOnly || isLocal imp.module do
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
    if isLocal mod then throw <| IO.userError s!"Project import leaked {mod}"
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
  IO.println s!"REPLAY {proofs.toList.length} theorem declarations in {modules} modules"
