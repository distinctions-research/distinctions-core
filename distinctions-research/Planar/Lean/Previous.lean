module

public import Comparison
public import QuantUpper
public import Concentration

@[expose] public section

/-!
# Reducing the smaller-size comparison to the explicit frame
-/

namespace Distinctions

/-- Apply a numerical estimate to the paired cluster frame at exponent 2−d. -/
theorem critical_lt_of_comparison (n : ℕ) (hn : 1 ≤ n) {x d : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hd : d < 2)
    (hnx : 2*(n:ℝ)*x = 1-2*x)
    (hb : (1-2*x)*x*((1/x)^d) + 2*(1-x)*((2/(1-x))^(d/2)) < 2) :
    critical n < 2-d := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  let b := Real.sqrt ((1-x)/2)
  have hy : 0 < (1-x)/2 := half_pos (sub_pos.mpr hx1)
  have hb0 : 0 < b := Real.sqrt_pos.mpr hy
  have hb2 : b^2 = (1-x)/2 := Real.sq_sqrt hy.le
  have eqx : x ^ ((2:ℝ)-d) = x^2 * ((1/x) ^ d) := by
    rw [Real.rpow_sub hx, Real.rpow_two, one_div, Real.inv_rpow hx.le, div_eq_mul_inv]
  have eqb : b ^ ((2:ℝ)-d) = ((1-x)/2) * ((2/(1-x)) ^ (d/2)) := by
    have eq : 2/(1-x) = (b^2)⁻¹ := by rw [hb2, inv_div]
    rw [Real.rpow_sub hb0, Real.rpow_two, eq, Real.inv_rpow (sq_nonneg b),
        ← Real.rpow_natCast_mul hb0.le, show (↑(2:ℕ):ℝ)*(d/2) = d by push_cast; ring,
        hb2, div_eq_mul_inv]
  obtain ⟨u,v,hu,he⟩ := symmetric_configuration n (2-d) x b hx.le hb0.le hb2
  apply critical_lt_of_better (sub_pos.mpr hd) u v hu
  rw [he, eqx, eqb]
  rw [← hnx] at hb
  linarith only [mul_lt_mul_of_pos_left hb hn0]

/-- At size five (q = 3 in the comparison), the powers reduce to
6^(5/23) and (12/5)^(5/46), with strict rational bounds. -/
theorem critical_two_lt : critical 2 < 2 - 1/(23/5) := by
  apply critical_lt_of_comparison 2 (by decide) (x:=1/6) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1:ℝ)/(1/6) = 6 by norm_num,
      show (2:ℝ)/(1-1/6) = 12/5 by norm_num,
      show (1:ℝ)/(23/5)/2 = 5/46 by norm_num,
      show (1:ℝ)/(23/5) = 5/23 by norm_num]
  linarith only [comparison_seven_powers.1,comparison_seven_powers.2]

/-- At all odd sizes m ≥ 7, the threshold for m−2 lines is strictly
below the comparison exponent used in the concentration estimate. -/
theorem critical_previous_bound (q : ℕ) (hq : 3 ≤ q) {k : ℝ}
    (reg : Regime (2*(q:ℝ)+1) k) : critical (q-1) < 2 - 1/k := by
  rcases reg with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
  · have hq3 : q = 3 := by exact_mod_cast (show (q:ℝ) = 3 by linarith)
    rw [hq3]
    exact critical_two_lt
  · let x := 1/(2*(q:ℝ))
    have hq0 : 0 < (q:ℝ) := by linarith
    have hx : 0 < x := by unfold x; positivity
    have h8 : x ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hd : 1/(797/1000*(2*(q:ℝ)+1-1)) = x/0.797 := by
      unfold x
      rw [add_sub_cancel_right]
      field_simp
      ring
    rw [hd]
    apply critical_lt_of_comparison (q-1) (by omega) hx (by linarith) (by apply (div_lt_iff₀ (by norm_num)).mpr; linarith)
    · rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
      unfold x
      field_simp
    · rw [show x/0.797/2 = x/(2*0.797) by ring]
      exact comparison_combined hx h8

/-- An equiangular triple wins at 1.59 by a strict integer power comparison. -/
theorem critical_one_lt : critical 1 < 159/100 := by
  obtain ⟨x,y,hu,he⟩ := symmetric_configuration 1 (159/100) (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num)
  apply critical_lt_of_better (by norm_num) x y hu
  have hpow : (1/2:ℝ)^((159:ℝ)/100) < 1/3 := by
    apply lt_of_pow_lt_pow_left₀ 100 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  rw [he, Nat.cast_one]
  linarith only [hpow]

end Distinctions
