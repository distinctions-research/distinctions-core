module

public import Distinctions.Observer.EncounterLoanSlots
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# The change of lender coordinates is isometric

Combine each ordered word with its reversal to check the adjoint.
Summing over all positions counts each contribution twice, even
on the diagonal. The checked involution then gives the isometry.
-/

namespace Distinctions.Observer.EncounterLoan
open scoped ComplexConjugate

theorem adjoint_pair (u v : Amplitudes) (p : Pair) :
    conj (mix u p) * v p + conj (mix u p.swap) * v p.swap =
    conj (u p) * mix v p + conj (u p.swap) * mix v p.swap := by
  rcases lt_trichotomy p.1 p.2 with h|h|h
  · simp [mix,h,lt_asymm h]
    ring
  · simp [mix,h]
  · simp [mix,h,lt_asymm h]
    ring

noncomputable def overlap (u v : Amplitudes) := ∑ p, conj (u p) * v p

theorem adjoint (u v : Amplitudes) : overlap (mix u) v = overlap u (mix v) := by
  have e := congrArg (fun f : Pair → ℂ => ∑ p, f p) (funext (adjoint_pair u v))
  have swap_sum (x y : Amplitudes) : (∑ p : Pair, conj (x p.swap) * y p.swap) = overlap x y :=
    Equiv.sum_comp (Equiv.prodComm Letter Letter) (fun p => conj (x p) * y p)
  simp only [Finset.sum_add_distrib,swap_sum] at e
  change overlap (mix u) v + overlap (mix u) v = overlap u (mix v) + overlap u (mix v) at e
  linear_combination e / 2

theorem isometry (u v : Amplitudes) :
    (∑ s : Slot, conj (encode u s.1 s.2) * encode v s.1 s.2) = overlap u v := by
  calc
    _ = overlap (mix u) (mix v) :=
      Equiv.sum_comp basis (fun p => conj (mix u p) * mix v p)
    _ = _ := by rw [adjoint,undo_mix]

end Distinctions.Observer.EncounterLoan
