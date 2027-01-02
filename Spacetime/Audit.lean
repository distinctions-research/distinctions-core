module
import Lean
import all Lean.Util.CollectAxioms
open Lean

/-- Audit every theorem in the local import tree, including private and generated ones. -/
public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Spacetime }] {} (level := .private)
  let mut proofs := 0
  let mut state : CollectAxioms.State := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Spacetime).isPrefixOf mod do continue
    for c in data.constants do
      let some idx := env.getModuleIdxFor? c.name | continue
      unless env.header.moduleNames[idx.toNat]! == mod do continue
      if let .axiomInfo _ := c then throw <| IO.userError s!"Local postulate {c.name}"
      let .thmInfo _ := c | continue
      if c.isUnsafe then throw <| IO.userError s!"Unsafe theorem {c.name}"
      let (used, next) := ((CollectAxioms.collectAndGet (fun _ _ => none) c.name).run env).run state
      state := next
      for a in used do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throw <| IO.userError s!"Unapproved dependency {a} in {c.name}"
      let name := privateToUserName c.name
      IO.println <| Json.compress <| Json.arr #[toJson mod.toString, toJson name.toString,
        toJson c.name.toString, toJson (used.map Name.toString)]
      proofs := proofs + 1
  if proofs == 0 then throw <| IO.userError "No theorems"
