module

public import Mathlib.Tactic.Linarith
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/- A pulse on any cyclic ordering with no fixed points.
   The ordering is supplied as a permutation. No finite case check. -/
namespace Distinctions.Recursion.C14
section Pulse
variable {I : Type} [DecidableEq I] (r : Equiv.Perm I)
def turn (w : I → Bool) (i : I) (x : I) : Bool :=
  if x = i ∨ x = r i then !(w x) else w x

theorem twice (w : I → Bool) (i : I) : turn r (turn r w i) i = w := by
  funext x
  simp only [turn]
  split <;> simp

def forward (z : (I → Bool) × I) : (I → Bool) × I :=
  let (w,i) := z
  if w i then (w,r.symm i) else
    if w (r i) then (turn r w i,i) else (w,i)

def rewind (z : (I → Bool) × I) : (I → Bool) × I :=
  let (w,i) := z
  if w (r i) then (w,r i) else
    if w i then (turn r w i,i) else (w,i)

theorem reverse_forward (z : (I → Bool) × I) : rewind r (forward r z) = z := by
  obtain ⟨w,i⟩ := z
  have a : turn r w i i = !(w i) := by simp [turn]
  have b : turn r w i (r i) = !(w (r i)) := by simp [turn]
  cases e : w i <;> cases f : w (r i) <;>
    simp [forward, rewind, e, f, a, b, twice]

theorem forward_reverse (z : (I → Bool) × I) : forward r (rewind r z) = z := by
  obtain ⟨w,i⟩ := z
  have a : turn r w i i = !(w i) := by simp [turn]
  have b : turn r w i (r i) = !(w (r i)) := by simp [turn]
  cases e : w i <;> cases f : w (r i) <;>
    simp [forward, rewind, e, f, a, b, twice]

def scattering : Equiv.Perm ((I → Bool) × I) :=
  ⟨forward r, rewind r, reverse_forward r, forward_reverse r⟩

end Pulse

/-- Count of predecessor classes assigned to a site with r ready sides. -/
def slots (d r : ℕ) : ℕ :=
  d - r + (if r = 0 then 0 else if r = d then 2 else 1)

theorem slot_bound {d r : ℕ} (h : 2 ≤ d) (k : r ≤ d) : slots d r ≤ d := by
  unfold slots
  split_ifs <;> omega

theorem tight_slots (d : ℕ) : slots d 0 = d := by simp [slots]

theorem unit_deficit {V P m : ℕ} (h : V ≤ 2*m+1) (k : m + P + 1 ≤ 4)
    (w : 2 ≤ P) : V ≤ m+P := by omega

theorem edge_account (sx bx by' f other : ℤ) (h : f + other = sx - bx) :
    f + (bx - by') + other = sx - by' := by omega

end Distinctions.Recursion.C14
open Distinctions.Recursion.C14
#print axioms twice
#print axioms reverse_forward
#print axioms forward_reverse
#print axioms scattering
#print axioms slot_bound
#print axioms tight_slots
#print axioms unit_deficit
#print axioms edge_account
