module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit cycle tails

The cost of each k-element support is bounded by 4^(k-1)/(k-1)!.
This file sums over supports. The asymptotic estimate uses only e ≤ 3.
The finite 1,000-card calculation uses the exact descending factorial
at the first term and an integer comparison of successive terms.
-/

namespace ShuffleWalk

open Nat Finset

/-- Union bound over all candidate cycle supports of size at least m. -/
noncomputable def tail (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc m n, (Nat.choose n k : ℝ) *
    ((4 : ℝ) ^ (k-1) / (Nat.factorial (k-1) : ℝ))

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h := (le_abs_self _).trans (Real.abs_exp_sub_one_le (x := 1) (by simp))
  rw [abs_one, mul_one] at h
  exact (sub_le_iff_le_add.mp h).trans (by norm_num)

/-- Keeping just the kth term of exp(k) gives k^k ≤ 3^k k!. -/
private theorem factorial_lower (k : ℕ) : k^k ≤ 3^k * k ! := by
  have e : Real.exp k = Real.exp 1 ^ k := by simpa only [mul_one] using Real.exp_natCast_mul k 1
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [e, div_le_iff₀ (Nat.cast_pos.mpr (factorial_pos k))] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_three k) (Nat.cast_nonneg _))
  exact_mod_cast h'

private theorem quartic_bound (k : ℕ) (hk : 16 ≤ k) : k^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8^4 by decide)
    calc
      _ = (8 * (k+1))^4 := (mul_pow ..).symm
      _ ≤ (9*k)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 9^4 * k^4 := mul_pow ..
      _ ≤ (8^4 * 2) * 2^k := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [pow_succ 2 k]; ring

private theorem square_factorial (n k : ℕ) (h : 100*n ≤ k^2) :
    2^k * (4*n)^k ≤ k ! ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 9^k from Nat.pow_pos (by decide))
  calc
    _ = (72*n)^k := by rw [← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ (k^2)^k := Nat.pow_le_pow_left (by omega) _
    _ = (k^k)^2 := by rw [← pow_mul, Nat.mul_comm 2 k, pow_mul]
    _ ≤ (3^k * k !)^2 := Nat.pow_le_pow_left (factorial_lower k) _
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]; rfl

private theorem factorial_previous (k : ℕ) (hk : 1 ≤ k) :
    k * (k-1)! = k ! := by
  simpa only [Nat.sub_add_cancel hk] using (Nat.factorial_succ (k-1)).symm

private theorem cycle_cost_nat (n m k : ℕ) (hm : 16 ≤ m)
    (hn : 100*n ≤ m^2) (hk : m ≤ k) :
    n.descFactorial k * 4^(k-1) * m^3 ≤ k ! * (k-1)! := by
  have h₁ : m^3 * k ≤ 2^k := by
    apply le_trans (Nat.mul_le_mul_right k (Nat.pow_le_pow_left hk 3))
    rw [← pow_succ]; exact quartic_bound k (by omega)
  have h₂ : n.descFactorial k * 4^(k-1) ≤ (4*n)^k := by
    rw [mul_comm, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))
      (n.descFactorial_le_pow k)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
  calc
    _ = (m^3 * k) * (n.descFactorial k * 4^(k-1)) := by ring
    _ ≤ 2^k * (4*n)^k := Nat.mul_le_mul h₁ h₂
    _ ≤ k ! ^ 2 := square_factorial n k (hn.trans (Nat.pow_le_pow_left hk _))
    _ = _ := by
      rw [mul_assoc (k !), mul_comm ((k-1)!), factorial_previous k (by omega), sq]

private theorem cycle_cost (n k d : ℕ) (hd : 0 < d)
    (h : n.descFactorial k * 4^(k-1) * d ≤ k ! * (k-1)!) :
    (Nat.choose n k : ℝ) * ((4 : ℝ) ^ (k-1) / ((k-1)! : ℝ)) ≤ 1 / (d : ℝ) := by
  rw [descFactorial_eq_factorial_mul_choose, mul_assoc (k !),
    mul_assoc (k !)] at h
  have h' := Nat.le_of_mul_le_mul_left h (factorial_pos k)
  rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr (factorial_pos _))
    (Nat.cast_pos.mpr hd), one_mul]
  exact_mod_cast h'

/-- A simple uniform tail tending to zero once m dominates the square root scale. -/
theorem tail_bound (n m : ℕ) (hm : 16 ≤ m) (hn : 100*n ≤ m^2) :
    tail n m ≤ (1 : ℝ) / m := by
  have mp : 0 < m := by omega
  have mp' : 0 < (m : ℝ) := Nat.cast_pos.mpr mp
  have hcard : (Icc m n).card ≤ m^2 := by rw [Nat.card_Icc]; omega
  unfold tail
  apply (Finset.sum_le_card_nsmul _ _ _ (fun k hk =>
    cycle_cost n k (m^3) (Nat.pow_pos mp) (cycle_cost_nat n m k hm hn
      (Finset.mem_Icc.mp hk).1))).trans
  rw [nsmul_eq_mul, ← mul_div_assoc, mul_one, Nat.cast_pow]
  rw [div_le_div_iff₀ (pow_pos mp' _) mp', one_mul, pow_succ (m : ℝ) 2]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) mp'.le

set_option maxRecDepth 4096 in
private theorem thousand_base :
    (1000 : ℕ).descFactorial 191 * 4^190 * 10^27 ≤ (191)! * (190)! := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem thousand_cost (k : ℕ) (hk : 191 ≤ k) :
    (1000 : ℕ).descFactorial k * 4^(k-1) * 10^27 ≤ k ! * (k-1)! := by
  induction k, hk using Nat.le_induction with
  | base => exact thousand_base
  | succ k hk ih =>
    have ratio : (1000 - k) * 4 ≤ (k+1) * k :=
      le_trans (show (1000-k)*4 ≤ 192*191 by omega) (Nat.mul_le_mul (by omega) hk)
    have p : 4^k = 4^(k-1) * (4 : ℕ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [Nat.descFactorial_succ, Nat.add_sub_cancel, p]
    calc
      _ = ((1000 : ℕ).descFactorial k * 4^(k-1) * 10^27) * ((1000-k)*4) := by ring
      _ ≤ (k ! * (k-1)!) * ((k+1)*k) := Nat.mul_le_mul ih ratio
      _ = ((k+1) * k !) * (k * (k-1)!) := by ring
      _ = _ := by rw [factorial_previous k (by omega), factorial_succ]

/-- All 810 admissible cycle sizes are covered. -/
theorem tail_1000 : tail 1000 191 ≤ (1 : ℝ) / 10^20 := by
  unfold tail
  apply (Finset.sum_le_card_nsmul _ _ _ (fun k hk =>
    cycle_cost 1000 k (10^27) (by decide) (thousand_cost k
      (Finset.mem_Icc.mp hk).1))).trans
  rw [Nat.card_Icc, nsmul_eq_mul]
  norm_num

end ShuffleWalk
