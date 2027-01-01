module

public import Distinctions.Observer.WitnessFormationOdd
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Imperfect sign exchange

Only a failure to reverse the output can excuse every bond on a
half-turn. This turns an observed wall deficit into a lower bound
on the frequency with which the reader breaks the symmetry.
-/

namespace Distinctions.Observer.WitnessFormation.Odd
open Finset Function

variable {A : Type} {m : ℕ} (rule : (Fin m → A) → Bool)
    (I : A → A)

def defect (x : Block A m) : ℕ :=
  if rule (headWindow x) = rule (headWindow (I ∘ x)) then 1 else 0

theorem balance (x : Block A m) :
    1 ≤ defect rule I x + ∑ i ∈ range (m+1), wall rule ((turn I)^[i] x) := by
  unfold defect
  split
  · omega
  · rename_i neq
    simpa only [zero_add] using opposite rule I x neq

theorem robust [Fintype A] (undo : Involutive I) (mass : Block A m → ℝ)
    (pos : ∀ x, 0 ≤ mass x) (norm : ∑ x, mass x = 1)
    (stable : ∀ x, mass (turn I x) = mass x) :
    1 ≤ (∑ x, mass x * (defect rule I x : ℝ)) +
      (m+1 : ℝ) * ∑ x, mass x * (wall rule x : ℝ) := by
  let t := Equiv.ofBijective (turn I : Block A m → Block A m)
    (Finite.injective_iff_bijective.mp (injective I undo))
  have steady (i : ℕ) :
      ∑ x, mass x * (wall rule ((turn I)^[i] x) : ℝ) =
      ∑ x, mass x * (wall rule x : ℝ) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ ih
      apply Fintype.sum_equiv t
      intro x
      change _ = mass (turn I x) * (wall rule ((turn I)^[i] (turn I x)) : ℝ)
      rw [stable, iterate_succ_apply]
  have h (x : Block A m) : mass x * (1 : ℝ) ≤
      mass x * ((defect rule I x + ∑ i ∈ range (m+1), wall rule ((turn I)^[i] x) : ℕ) : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (pos x)
    exact_mod_cast balance rule I x
  have total := sum_le_sum (s := univ) fun x _ => h x
  simp only [mul_one, norm, Nat.cast_add, Nat.cast_sum, mul_add, mul_sum, sum_add_distrib] at total
  rw [sum_comm (s := univ) (t := range (m+1))] at total
  simpa only [steady, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using total

end Distinctions.Observer.WitnessFormation.Odd
