module

public import Std

@[expose] public section

/-! ReturnHome XXII · Discrete consequences of the occupied matching law.
The operator identities, spectral estimates and infinite limits are in cost/Cost.md. -/
namespace ReturnHome22.Cost
open Lean.Grind
set_option maxHeartbeats 1500000

/-- A job address is measured in a fixed dressed frame. -/
def delivery {α : Type} (u v : α → α) (x : α) := v (u x)

theorem telescope {α : Type} (u v w : α → α)
    (hv : ∀ x, v (v x) = x) (x : α) :
    delivery v w (delivery u v x) = delivery u w x := by
  simp [delivery,hv]

theorem endpoint {α : Type} (u v : α → α)
    (hv : ∀ x, v (v x) = x) (x : α) :
    delivery u v x = x ↔ u x = v x := by
  unfold delivery
  constructor
  · intro h
    have hh := congrArg v h
    rw [hv] at hh
    exact hh
  · intro h
    rw [h,hv]

/-- One direction of each of the original matchings can touch a given site. -/
def incident (x y : Option Nat) : Nat :=
  if x = y then 0 else (if x.isSome then 1 else 0) + (if y.isSome then 1 else 0)
def moved (x y : Option Nat) : Nat := if x = y then 0 else 1

theorem localCount (x y : Option Nat) :
    moved x y ≤ incident x y ∧ incident x y ≤ 2 * moved x y := by
  cases x <;> cases y <;> simp [moved,incident]
  split <;> decide

theorem matchingCount (a b : Nat) (h : a ≤ 2*b ∧ 2*b ≤ 2*a) :
    b ≤ a ∧ a ≤ 2*b := by omega

/-- Alert bound at three possible assignment sectors. -/
theorem threeSectorIdentity {R : Type} [CommRing R] (a b c : R) :
    3*(a^2+b^2+c^2)-(a+b+c)^2=(a-b)^2+(b-c)^2+(c-a)^2 := by grind

theorem spectralBoundIdentity {R : Type} [CommRing R] (r x : R) :
    1-(2*r*x^2-r^2*x^4)=(1-r*x^2)^2 := by grind

/-- At degree three the self-weight is 29/32 and neighbor weights are 1/32. -/
theorem cubicRateControl :
    32^2-(29^2+3)=180 ∧ 32^2*45=256*180 ∧ 256*36>42*45 := by decide

/-- The measured moment triples in the supplement violate both target ratios. -/
theorem lineRatios :
    15*36>42*2^2 ∧ 160*216>324*2^3 ∧
    36*36>42*4^2 ∧ 400*216>324*4^3 := by decide

#print axioms telescope
#print axioms endpoint
#print axioms localCount
#print axioms matchingCount
#print axioms threeSectorIdentity
#print axioms spectralBoundIdentity
#print axioms cubicRateControl
#print axioms lineRatios
end ReturnHome22.Cost
