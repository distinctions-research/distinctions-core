module

public import Lean

@[expose] public section

/-!
# Export local theorem references from the built library

Emit a JSON array per theorem containing its module, source-facing name,
kernel name and the project theorem constants in its proof expression.
Names are joined to source locations by index_lean.py. Definitions and
type-only dependencies are deliberately outside this graph.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Distinctions}] {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Distinctions).isPrefixOf mod do continue
    for c in data.constants do
      let .thmInfo th := c | continue
      let some i := env.getModuleIdxFor? th.name | continue
      unless env.header.moduleNames[i.toNat]! == mod do continue
      let mut used := #[]
      for dep in th.value.getUsedConstants do
        let some j := env.getModuleIdxFor? dep | continue
        unless (`Distinctions).isPrefixOf env.header.moduleNames[j.toNat]! do continue
        let some (.thmInfo _) := env.find? dep | continue
        used := used.push dep.toString
      IO.println <| Json.compress <| Json.arr #[
        toJson mod.toString, toJson (privateToUserName th.name).toString,
        toJson th.name.toString, toJson used]
