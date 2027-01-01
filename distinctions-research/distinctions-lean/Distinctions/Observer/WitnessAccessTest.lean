module

public import Distinctions.Observer.WitnessAccessProduct
public import Distinctions.Observer.WitnessAccessSignal

@[expose] public section

/-!
# Testing the exchange on independent resident inputs

The control has already been factored into a scalar phase and a sign D.
After cancelling the phase, two transport equations suffice. Only product
inputs must be available. The occupancy of a negative sector follows.
-/
namespace Distinctions.Observer.WitnessAccess.Resident
open Signal
variable {A B I K : Type} [Ring A] [StarRing A] [Fintype B] [DecidableEq B]
  [Fintype I] [Field K] [IsAlgClosed K]

/-- A product vector can be prepared and its state assigns zero to
operators vanishing on that vector. No choice of eigenbasis is supplied. -/
def Independent (π : A →+* Matrix B B (Module.End K (I → K)))
    (allowed : (A →+ ℝ) → Prop) : Prop :=
  ∀ v : B → K, ∀ w : I → K, v ≠ 0 → w ≠ 0 →
    ∃ ω : A →+ ℝ, allowed ω ∧ ω 1 = 1 ∧
      ∀ a, act (π a) (fun j => v j • w) = 0 → ω a = 0

theorem calibrated (C : Control A) (π : A →+* Matrix B B (Module.End K (I → K)))
    (faithful : Function.Injective π)
    {S M L : Matrix (B × B) (B × B) (Module.End K (I → K))}
    (left : L * M = 1) (base : S * M = M * onFirst B (π C.D))
    (changed : S * (M * onSecond B (π C.D)) = (M * onSecond B (π C.D)) * onFirst B (π C.D))
    {allowed : (A →+ ℝ) → Prop} (inputs : Independent π allowed)
    (s t : Bool) (safe : ∀ ω, allowed ω → 1/2 ≤ C.success ω s t) :
    C.D = 1 ∧ ∀ ω : A →+ ℝ, ω 1 = 1 → ∀ x y, C.success ω x y = 3/4 := by
  apply C.uniform allowed s t _ safe
  intro wrong
  have comm := (overlap_iff_blocks (π C.D) (π C.D)).mp
    ((changed_turn_iff_commutes _ left base).mp changed)
  have sq : π C.D * π C.D = 1 := by rw [← map_mul, C.dsq, map_one]
  have bad : π C.D ≠ 1 := fun h => wrong (faithful (h.trans (map_one π).symm))
  obtain ⟨v,w,vn,wn,h⟩ := wrong_product (π C.D) sq comm bad
  obtain ⟨ω,ok,unit,zero⟩ := inputs v w vn wn
  refine ⟨ω,ok,unit,?_⟩
  have e := zero (C.D + 1) (by
    rw [map_add,map_one]
    let z := fun j => v j • w
    have add : act (π C.D + 1) z = act (π C.D) z + act (1 : Matrix B B (Module.End K (I → K))) z := by
      ext i
      simp [act, Finset.sum_add_distrib]
    rw [add,act_one,h,neg_add_cancel])
  rw [map_add,unit] at e
  exact eq_neg_of_add_eq_zero_left e

end Distinctions.Observer.WitnessAccess.Resident
