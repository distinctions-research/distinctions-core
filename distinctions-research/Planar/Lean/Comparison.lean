import Basic

/-!
# A uniform upper comparison for the preceding odd size

In the comparison for m-2 lines, use (m-3)/2 copies of each cluster
and one singleton, with cluster parameter x = 1/(m-1).
The special case m = 7 is settled by two integer powers.
For every m ≥ 9, a cubic bound works uniformly with k = .797(m-1).
-/

namespace Distinctions

/-- The two integer comparisons at m = 7, lifted to real exponents. -/
theorem comparison_seven_powers :
    (6:ℝ) ^ ((5:ℝ)/23) < 3/2 ∧ (12/5:ℝ) ^ ((5:ℝ)/46) < 11/10 := by
  constructor
  · apply lt_of_pow_lt_pow_left₀ 23 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 46 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 12/5)]
    norm_num

/-- A polynomial upper bound after clearing both positive denominators. -/
theorem comparison_polynomial {x : ℝ} (hx : 0 ≤ x) (h8 : x ≤ 1/8) :
    let a : ℝ := 1/12 + 1.485*x
    let b : ℝ := 0.6932 + 0.3068*x - x^2/2
    let P : ℝ := 2*0.797-a
    let Q : ℝ := 4*0.797*(1-x)-x*b
    (-1+4*x^2)*P*Q + 2*(1-2*x)^2*a*Q + 4*(1-2*x)*(1-x)*b*P < 0 := by
  intro a b P Q
  let V := -0.095+2.47*x-20.4*x^2+50.2*x^3
  have hv : V < 0 := by
    have t := mul_nonneg (sq_nonneg (x-0.09))
      (show 0 ≤ 20.4-50.2*(x+0.18) by linarith only [h8])
    unfold V
    linarith only [t,h8]
  apply lt_of_le_of_lt _ hv
  have h5 := mul_le_mul_of_nonneg_left h8 (pow_nonneg hx 4)
  have h6 := mul_le_mul_of_nonneg_left h8 (pow_nonneg hx 5)
  dsimp only [P,Q,a,b,V]
  linarith only [hx, sq_nonneg x, pow_nonneg hx 3, pow_nonneg hx 4, h5, h6]

/-- Constants for the logarithmic tangent and the second exponential. -/
theorem comparison_logs : Real.log 12 ≤ 2.485 ∧ Real.log 2 ≤ 0.6932 := by
  constructor
  · apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 12)).mpr
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.485) 11)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  · apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.6932) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem comparison_exp {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + 2*u/(2-u) := by
  have h := Real.exp_bound' hu hu1 (n:=3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ (by linarith only [hu1] : 0 < 2-u)).mpr
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 2-u by linarith only [hu1]),
    pow_nonneg hu 3, pow_nonneg hu 4]

/-- This strengthening of −log(1−x) ≤ x/(1−x) follows already from
the second-order Taylor lower bound for the exponential. -/
theorem comparison_log_sub {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    (1-x) * (-Real.log (1-x)) ≤ x - x^2/2 := by
  have hpos : 0 < 1-x := sub_pos.mpr hx1
  rw [mul_comm, ← le_div_iff₀ hpos, ← Real.log_inv]
  apply (Real.log_le_iff_le_exp (inv_pos.mpr hpos)).mpr
  have hn : 0 ≤ x-x^2/2 := by nlinarith only [hx,hx1]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (div_nonneg hn hpos.le) 3)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  field_simp
  apply (div_le_div_iff₀ hpos (by positivity)).mpr
  linarith only [mul_nonneg (pow_nonneg hx 4) (sq_nonneg (1-x))]

private theorem comparison_rpow {r u a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hb : 0 < b) (hab : a ≤ b) (h : Real.log r * u ≤ a / b) :
    r ^ u ≤ 1 + 2*a/(2*b-a) := by
  rw [Real.rpow_def_of_pos hr]
  refine (Real.exp_le_exp.mpr h).trans ?_
  have h1 := comparison_exp (div_nonneg ha hb.le) ((div_le_one hb).mpr hab)
  have hpos : 0 < 2*b-a := by linarith
  have hpos' : 0 < 2-a/b := by
    linarith only [(div_le_one hb).mpr hab]
  apply le_trans h1
  apply le_of_eq
  congr 1
  field_simp

theorem comparison_powers {x : ℝ} (hx : 0 < x) (h8 : x ≤ 1/8) :
    let a : ℝ := 1/12 + 1.485*x
    let b : ℝ := 0.6932 + 0.3068*x - x^2/2
    let P : ℝ := 2*0.797-a
    let Q : ℝ := 4*0.797*(1-x)-x*b
    0 < P ∧ 0 < Q ∧
    (1/x) ^ (x/0.797) ≤ 1+2*a/P ∧
    (2/(1-x)) ^ (x/(2*0.797)) ≤ 1+2*(x*b)/Q := by
  intro a b P Q
  have hx1 : x < 1 := by linarith only [h8]
  have hy : 0 < 1-x := sub_pos.mpr hx1
  have ha : a ≤ 0.797 := by unfold a; linarith only [h8]
  have hb : 0 ≤ b := by
    unfold b
    nlinarith only [hx,h8]
  have hb1 : b ≤ 1 := by
    unfold b
    linarith only [h8,sq_nonneg x]
  have hb2 : x*b ≤ 2*0.797*(1-x) := by
    refine (mul_le_mul_of_nonneg_left hb1 hx.le).trans ?_
    linarith only [h8]
  refine ⟨by unfold P; linarith only [ha], by unfold Q; linarith only [hy,hb2], ?_, ?_⟩
  · apply comparison_rpow (by positivity) (by unfold a; positivity) (by norm_num) ha
    have h := Real.log_le_sub_one_of_pos (x:=(1/x)/12) (by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have hg : Real.log (1/x) ≤ (1/x)/12 + 1.485 := by
      linarith only [h,comparison_logs.1]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 0.797)]
    refine (mul_le_mul_of_nonneg_right hg hx.le).trans ?_
    unfold a
    apply le_of_eq
    field_simp
    ring
  · unfold Q
    rw [show 4*0.797*(1-x) = 2*(2*0.797*(1-x)) by ring]
    apply comparison_rpow (by positivity) (mul_nonneg hx.le hb) (by positivity) hb2
    have hl : (1-x) * Real.log (2/(1-x)) ≤ b := by
      rw [Real.log_div (by norm_num) hy.ne']
      unfold b
      linarith only [mul_le_mul_of_nonneg_left comparison_logs.2 hy.le,comparison_log_sub hx.le hx1]
    rw [← mul_div_assoc,div_le_div_iff₀ (by norm_num : (0:ℝ) < 2*0.797)
      (by positivity : 0 < 2*0.797*(1-x))]
    linarith only [mul_le_mul_of_nonneg_left hl hx.le]

/-- The reduced difference in symmetric energy is strictly negative. -/
theorem comparison_combined {x : ℝ} (hx : 0 < x) (h8 : x ≤ 1/8) :
    (1-2*x)*x*((1/x) ^ (x/0.797)) + 2*(1-x)*((2/(1-x)) ^ (x/(2*0.797))) < 2 := by
  let a : ℝ := 1/12 + 1.485*x
  let b : ℝ := 0.6932 + 0.3068*x - x^2/2
  let P : ℝ := 2*0.797-a
  let Q : ℝ := 4*0.797*(1-x)-x*b
  obtain ⟨hP,hQ,hA,hB⟩ := comparison_powers hx h8
  change 0 < P at hP
  change 0 < Q at hQ
  have hf : 0 < 1-2*x := by linarith only [h8]
  have hg : 0 < 1-x := by linarith only [h8]
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hA
    (by positivity : 0 ≤ (1-2*x)*x))
    (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*(1-x)))) ?_
  change (1-2*x)*x*(1+2*a/P)+2*(1-x)*(1+2*(x*b)/Q) < 2
  have hpoly : (-1+4*x^2)*P*Q+2*(1-2*x)^2*a*Q+4*(1-2*x)*(1-x)*b*P < 0 :=
    comparison_polynomial hx.le h8
  have haux : (1-2*x) * ((1-2*x)*x*(1+2*a/P)+2*(1-x)*(1+2*(x*b)/Q)-2) * (P*Q) =
      x*((-1+4*x^2)*P*Q+2*(1-2*x)^2*a*Q+4*(1-2*x)*(1-x)*b*P) := by
    field_simp
    ring
  have hn : (1-2*x) * ((1-2*x)*x*(1+2*a/P)+2*(1-x)*(1+2*(x*b)/Q)-2) * (P*Q) < 0 :=
    haux ▸ mul_neg_of_pos_of_neg hx hpoly
  have hn' := neg_of_mul_neg_left hn (mul_nonneg hP.le hQ.le)
  exact sub_neg.mp (neg_of_mul_neg_right hn' hf.le)

end Distinctions
