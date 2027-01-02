module

public import Spacetime.Symmetry

@[expose] public section

namespace Closure.Anonymous
variable {C : Type} [DecidableEq C]

/-- Consecutive contacts share an edge. The next pair is the last
two outputs, so two consecutive handovers replace both original sites. -/
def nextPair (p : Pair C) (x : C) : Pair C := (scatter (p.1,p.2,x)).2
def walk (p : Pair C) : List C → Pair C
  | [] => p
  | z::tail => walk (nextPair p z) tail

theorem pass (a b : C) (ab : a ≠ b) : nextPair (a,b) a = (a,b) := by
  simp [nextPair,scatter,ab]

theorem transfer (a b : C) (ab : a ≠ b) (n : Nat) :
    walk (a,b) (List.replicate n a) = (a,b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,walk,pass a b ab,ih]

theorem future_probe (a b : C) (ab : a ≠ b) (n : Nat) (z : C) :
    let r := walk (a,b) (List.replicate n a)
    (scatter (r.1,r.2,z)).2.2 = tau a b z := by
  simp only [transfer a b ab]
  exact (all_ports a b z ab).1

/-- For a fixed first color the relay stock is independent of the
second. A later probe can expose the distinction after any length. -/
theorem relay_separates (a b c : C) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (n : Nat) :
    let r := walk (a,b) (List.replicate n a)
    let s := walk (a,c) (List.replicate n a)
    (scatter (r.1,r.2,a)).2.2 ≠ (scatter (s.1,s.2,a)).2.2 := by
  simpa only [transfer a b ab,transfer a c ac,(all_ports a b a ab).1,
    (all_ports a c a ac).1,left] using bc

/-- At any active contact, a single carrier's before/after labels
determine the same operation as every other carrier's. -/
theorem common_change (a b : C) (ab : a ≠ b) (z : C) :
    let t := scatter (a,b,a)
    tau a t.1 z = tau b t.2.1 z ∧ tau b t.2.1 z = tau a t.2.2 z := by
  simp only [scatter,tau]; grind

#print axioms transfer
#print axioms future_probe
#print axioms relay_separates
#print axioms common_change
end Closure.Anonymous
