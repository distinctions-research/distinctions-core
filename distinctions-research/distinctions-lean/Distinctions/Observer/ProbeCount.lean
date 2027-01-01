module

public import Distinctions.Observer.ProbeBudget

@[expose] public section

/-!
# Counting complete probe blocks

Measure a block by the increase in the square root of its starting
slot. The dyadic certificate controls both square roots in the
difference of squares. Each complete block therefore consumes at
least one unit of a common budget, even at the four-slot minimum.
The terminal partial block can be charged separately.
-/

noncomputable section
namespace Distinctions.Observer.ProbeScale
open Finset Real

theorem block_step {t j K : ℕ} (hj : j ≤ K) :
    1 ≤ 5 * √((K:ℝ)+1) * (√((t:ℝ) + width t j) - √(t:ℝ)) := by
  let w : ℝ := width t j
  let R := √((K:ℝ)+1)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hw : 4 ≤ w := by unfold w; exact_mod_cast (ProbeScale.floor t j)
  have ht : (t:ℝ) ≤ 4*w^2*((K:ℝ)+1) := by
    have h := (certificate t j).2.le.trans
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hj))
    unfold w
    exact_mod_cast h
  have hp : 0 < w := by linarith
  have hsq : R^2 = (K:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hbase : √(t:ℝ) ≤ 2*w*R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,hsq]
    linarith
  have hend : √((t:ℝ)+w) ≤ 3*w*R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,hsq]
    nlinarith [show 0 ≤ w^2 * (K:ℝ) by positivity]
  have hdiff := sub_nonneg.mpr (Real.sqrt_le_sqrt
    (show (t:ℝ) ≤ (t:ℝ)+w by linarith))
  have hu : √((t:ℝ)+w) + √(t:ℝ) ≤ w * (5*R) := by linarith
  have he : (√((t:ℝ)+w) + √(t:ℝ)) * (√((t:ℝ)+w) - √(t:ℝ)) = w := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (t:ℝ)+w),
      Real.sq_sqrt (by positivity : 0 ≤ (t:ℝ))]
  have h := mul_le_mul_of_nonneg_right hu hdiff
  rw [he,mul_assoc w] at h
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact h

theorem elapsed (n K : ℕ) (t j : ℕ → ℕ)
    (hs : ∀ i < n, t (i+1) = t i + width (t i) (j i))
    (hj : ∀ i < n, j i ≤ K) :
    (n:ℝ) ≤ 5 * √((K:ℝ)+1) * (√(t n:ℝ) - √(t 0:ℝ)) := by
  have h (i : ℕ) (hi : i ∈ range n) :
      (1:ℝ) ≤ 5 * √((K:ℝ)+1) * (√(t (i+1):ℝ) - √(t i:ℝ)) := by
    rw [hs i (mem_range.mp hi),Nat.cast_add]
    exact block_step (hj i (mem_range.mp hi))
  have hc := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum,
    sum_range_sub (fun i => √(t i:ℝ))] at hc
  exact hc

/-- Slots start at one. The final endpoint is exclusive. The count of
completed blocks needs neither monotonicity nor exactness of j. -/
theorem complete_count {n m K : ℕ} {t j : ℕ → ℕ} (ht : 1 ≤ t 0)
    (hs : ∀ i < n, t (i+1) = t i + width (t i) (j i))
    (hj : ∀ i < n, j i ≤ K) (hend : t n ≤ m+1) :
    (n:ℝ) ≤ 5 * √((m:ℝ)*((K:ℝ)+1)) := by
  have h₀ : (1:ℝ) ≤ √(t 0:ℝ) :=
    Real.le_sqrt_of_sq_le (by simpa using (show (1:ℝ) ≤ t 0 by exact_mod_cast ht))
  have h₁ : √(t n:ℝ) ≤ √(m:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    have hm : (t n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hend
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)),Real.sqrt_nonneg (m:ℝ)]
  refine (elapsed n K t j hs hj).trans ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ (m:ℝ)),mul_comm (√(m:ℝ)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The number of available slots in a truncated block is bounded
even if every ordinary prediction there is wrong. -/
theorem partial_count {t j m : ℕ} (ht : t ≤ m) (h : m+1 ≤ t + width t j) :
    ((m+1-t : ℕ):ℝ) ≤ max 4 (√(m:ℝ)) := by
  have hp : ((m+1-t : ℕ):ℝ) ≤ width t j := by
    exact_mod_cast (show m+1-t ≤ width t j by omega)
  refine hp.trans ?_
  rcases (certificate t j).1 with hw|hw
  · rw [hw]
    exact le_max_of_le_left (by norm_num)
  · apply le_max_of_le_right
    apply Real.le_sqrt_of_sq_le
    have hf : width t j ^ 2 ≤ m := by
      have he := hw.trans ht
      nlinarith [Nat.zero_le (width t j ^ 2 * j)]
    exact_mod_cast hf

end Distinctions.Observer.ProbeScale
