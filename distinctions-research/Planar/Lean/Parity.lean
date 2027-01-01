module

public import Basic

@[expose] public section

/-!
# An odd number of bounded projections

Rounding a single coordinate to a sign does not increase the objective if the
sign is chosen opposite to the sum of the remaining coordinates and the offset.
A square of an odd integer then gives the desired obstruction.
-/

open scoped BigOperators

namespace Distinctions

/-- Every shifted sum has a rounding to signs whose square is bounded by
the shifted square plus the total defect from having unit modulus. -/
private theorem round_signs {ι : Type*} (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (s : Finset ι) (z : ℝ) :
    ∃ k : ℕ, k ≤ s.card ∧
      (z + (2 * (k : ℝ) - (s.card : ℝ))) ^ 2 ≤
        (z + ∑ i ∈ s, a i) ^ 2 + ∑ i ∈ s, (1 - (a i) ^ 2) := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, Finset.sum_insert hi]
    obtain ⟨hl, hu⟩ := abs_le.mp (ha i)
    rcases le_total 0 (z + ∑ j ∈ s, a j) with h | h
    · obtain ⟨k, hk, hsq⟩ := ih (z - 1)
      refine ⟨k, Nat.le_succ_of_le hk, ?_⟩
      push_cast
      have hprod := mul_nonneg h (show 0 ≤ a i + 1 by linarith only [hl])
      linarith only [hsq, hprod]
    · obtain ⟨k, hk, hsq⟩ := ih (z + 1)
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      push_cast
      have hprod := mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr hu)
      linarith only [hsq, hprod]

/-- A scalar projection bound for any odd collection of unit vectors. -/
theorem odd_projection (q : ℕ) (a : Fin (2*q+1) → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    1 ≤ (∑ i, a i)^2 + ∑ i, (1 - (a i)^2) := by
  obtain ⟨k, _, h⟩ := round_signs a ha Finset.univ 0
  rw [Finset.card_univ, Fintype.card_fin, zero_add, zero_add] at h
  apply le_trans _ h
  push_cast
  rcases le_or_gt k q with hk | hk
  · have h1 : (k : ℝ) ≤ q := by exact_mod_cast hk
    have h2 : 2 * (k : ℝ) - (2 * q + 1) ≤ -1 := by linarith only [h1]
    nlinarith only [h2, sq_nonneg (2 * (k : ℝ) - (2 * q + 1) + 1)]
  · have h1 : (q : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hk
    have h2 : 1 ≤ 2 * (k : ℝ) - (2 * q + 1) := by linarith only [h1]
    nlinarith only [h2, sq_nonneg (2 * (k : ℝ) - (2 * q + 1) - 1)]

end Distinctions
