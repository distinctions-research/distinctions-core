module

public import Tail
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exponential decay at six times the square root of the deck size

Using the kth summand of exp(k) gives k! ≥ (k/e)^k. For k² ≥ 36 n
the total cost of k-element supports is at most (k/4) (e²/9)^k.
A telescoping majorant sums these estimates without a factor of n.
-/

namespace ShuffleWalk

open Nat Finset

/-- The exponential base is less than one, with a convenient rational bound. -/
theorem cycle_ratio_le : Real.exp 1 ^ 2 / 9 ≤ (6 : ℝ) / 7 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have he : Real.exp 1 ≤ 11/4 := by linarith
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le he 2)
    (by norm_num : (0 : ℝ) ≤ 9)).trans (by norm_num)

private theorem geometric_cost (n k : ℕ) (hk : 1 ≤ k) (h : 36*n ≤ k^2) :
    (n.choose k : ℝ) * (4^(k-1) / ((k-1)! : ℝ)) ≤
      (k : ℝ)/4 * (Real.exp 1 ^ 2 / 9)^k := by
  have prev : (k ! : ℝ) = (k : ℝ) * ((k-1)! : ℝ) := by
    exact_mod_cast (show k ! = k * (k-1)! by
      simpa only [Nat.sub_add_cancel hk] using Nat.factorial_succ (k-1))
  have four : (4 : ℝ)^k = 4^(k-1) * 4 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have fp : 0 < ((k-1)! : ℝ) := Nat.cast_pos.mpr (factorial_pos _)
  have le : 4 * (n : ℝ) ≤ (k : ℝ)^2 / 9 := by
    have hh : 36 * (n : ℝ) ≤ (k : ℝ)^2 := by exact_mod_cast h
    linarith
  have e : Real.exp k = Real.exp 1 ^ k := by simpa only [mul_one] using Real.exp_natCast_mul k 1
  have expBound := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [e] at expBound
  calc
    _ = (k : ℝ)/4 * ((n.choose k : ℝ) * 4^k / (k ! : ℝ)) := by
      rw [prev, four]
      field_simp
    _ ≤ (k : ℝ)/4 * ((((n : ℝ)^k / k !) * 4^k) / (k ! : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (by positivity)
    _ = (k : ℝ)/4 * ((4 * (n : ℝ))^k / (k ! : ℝ)^2) := by
      rw [mul_pow]
      ring
    _ ≤ (k : ℝ)/4 * ((((k : ℝ)^2 / 9)^k) / (k ! : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) le k) (sq_nonneg _)
    _ = (k : ℝ)/4 * ((((k : ℝ)^k / k !)^2) / 9^k) := by
      rw [div_pow, div_pow, ← pow_mul (k : ℝ), Nat.mul_comm 2 k, pow_mul (k : ℝ)]
      ring
    _ ≤ (k : ℝ)/4 * ((Real.exp 1 ^ k)^2 / 9^k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) expBound 2
    _ = _ := by rw [div_pow, ← pow_mul (Real.exp 1), Nat.mul_comm k 2, pow_mul (Real.exp 1)]

private noncomputable def majorant (k : ℕ) : ℝ :=
  7 * ((k : ℝ) + 6) / 4 * (Real.exp 1 ^ 2 / 9)^k

private theorem majorant_step (k : ℕ) :
    (k : ℝ)/4 * (Real.exp 1 ^ 2 / 9)^k ≤ majorant k - majorant (k+1) := by
  unfold majorant
  rw [Nat.cast_add_one, pow_succ _ k]
  have h := mul_le_mul_of_nonneg_left cycle_ratio_le
    (show 0 ≤ 7 * ((k : ℝ) + 7) / 4 * (Real.exp 1 ^ 2 / 9)^k by positivity)
  linarith only [h]

/-- Exponential walk-side error at the paper's cutoff, valid also for
an empty event when the cutoff reaches or exceeds the deck size. -/
theorem tail_sharp (n K : ℕ) (h : 36*n ≤ K^2) :
    tail n (K+1) ≤ 7 * ((K : ℝ) + 7) / 4 * (Real.exp 1 ^ 2 / 9)^(K+1) := by
  have start : majorant (K+1) = 7 * ((K : ℝ) + 7) / 4 * (Real.exp 1 ^ 2 / 9)^(K+1) := by
    unfold majorant
    rw [Nat.cast_add_one]
    ring
  rw [← start, tail, show Icc (K+1) n = Ico (K+1) (n+1) by ext k; simp only [mem_Icc,mem_Ico]; omega]
  by_cases le : K+1 ≤ n+1
  · apply le_trans (b := ∑ k ∈ Ico (K+1) (n+1), (-majorant (k+1) - -majorant k))
    · refine Finset.sum_le_sum fun k hk => ?_
      have lo := (Finset.mem_Ico.mp hk).1
      rw [neg_sub_neg]
      exact (geometric_cost n k (by omega) (h.trans (Nat.pow_le_pow_left (by omega) 2))).trans
        (majorant_step k)
    rw [sum_Ico_sub (fun k => -majorant k) le, neg_sub_neg]
    exact sub_le_self _ (by unfold majorant; positivity)
  · rw [Ico_eq_empty_of_le (by omega), sum_empty]
    unfold majorant
    positivity

end ShuffleWalk
