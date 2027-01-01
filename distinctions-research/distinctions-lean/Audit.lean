module

public import Lean
public import Distinctions

@[expose] public section

/-!
Check dependencies transitively, including private and compiler-generated
theorems. Only the three standard axioms allowed by the archive are accepted.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  -- Share the visited set across declarations to traverse Mathlib only once.
  let mut seen : Lean.CollectAxioms.State := {}
  for (name, c) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[idx.toNat]!
    unless (`Distinctions).isPrefixOf origin do continue
    if let .axiomInfo a := c then
      unless a.isUnsafe do throwError "new axiom: {name}"
    if let .thmInfo _ := c then
      seen := (((Lean.CollectAxioms.collect name).run env).run seen).2
      for ax in seen.axioms do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "unapproved dependency {ax} in {name}"
      counts := counts.insert origin (counts.getD origin 0 + 1)
      total := total + 1
  if total == 0 then throwError "no theorems found"
  for (origin, count) in counts.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    IO.println s!"{origin} {count}"
  IO.println s!"PASS {total} theorem declarations including auxiliaries"
