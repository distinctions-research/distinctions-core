module

public import Lean

/-!
Print the transitive dependencies of each project theorem, including generated
helpers. Follow the same expressions as Lean's CollectAxioms. Reverse the graph
once, then propagate each dependency back to its users, including cycles through
inductive types. The last comparison is an independent library-wide check.
-/
open Lean

private def deps (c : ConstantInfo) : Array Name :=
  match c with
  | .axiomInfo _ | .quotInfo _ => #[]
  | .inductInfo i => i.type.getUsedConstants ++ i.ctors.toArray
  | .ctorInfo i => i.type.getUsedConstants
  | .recInfo i => i.type.getUsedConstants
  | .defnInfo i => i.type.getUsedConstants ++ i.value.getUsedConstants
  | .thmInfo i => i.type.getUsedConstants ++ i.value.getUsedConstants
  | .opaqueInfo i => i.type.getUsedConstants ++ i.value.getUsedConstants

private abbrev Graph := Std.HashMap Name (List Name)

private def ancestors (users : Graph) (a : Name) : NameSet := Id.run do
  let mut todo := #[a]
  let mut reached : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if reached.contains n then continue
    reached := reached.insert n
    for u in users.getD n [] do todo := todo.push u
  return reached

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "Supply one or more module names"
  let roots := args.toArray.map String.toName
  let env ← importModules (roots.map fun n => { module := n }) {}
  let mut proofs : Array (Name × Name) := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf mod) do continue
    for c in data.constants do
      let some i := env.getModuleIdxFor? c.name | continue
      unless env.header.moduleNames[i.toNat]! == mod do continue
      if c.isUnsafe then continue
      if let .axiomInfo _ := c then throw <| IO.userError s!"Local postulate {c.name}"
      if let .thmInfo _ := c then proofs := proofs.push (mod, c.name)
  if proofs.isEmpty then throw <| IO.userError "No proofs"
  let mut users : Graph := {}
  let mut todo := proofs.map Prod.snd
  let mut seen : NameSet := {}
  let mut found := #[]
  let kernel := env.checked.get
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := kernel.find? n | throw <| IO.userError s!"Missing {n}"
    if let .axiomInfo _ := c then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unapproved dependency {n}"
      found := found.push n
    for d in deps c do
      users := users.insert d (n :: users.getD d [])
      todo := todo.push d
  let ordered := found.qsort (fun a b => a.toString < b.toString)
  let sets := ordered.map fun a => (a, ancestors users a)
  let mut audit : NameSet := {}
  for (mod, n) in proofs do
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
      { fileName := "<footprint>", fileMap := default } { env }
    for ax in axs do audit := audit.insert ax
    let used := sets.filterMap fun (a, s) => if s.contains n then some a.toString else none
    IO.println <| Json.compress <| Json.arr #[
      toJson mod.toString, toJson (privateToUserName n).toString, toJson n.toString, toJson used]
  unless ordered == audit.toList.toArray.qsort (fun a b => a.toString < b.toString) do
    throw <| IO.userError "Footprint disagrees with CollectAxioms"
