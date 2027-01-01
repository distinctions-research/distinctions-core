import QuantUpper

/-!
# A logarithmic refinement of the explicit comparison

For t = 2q, the bound below has denominator
(t−1) log 2 + 2 log t + 1, with leading coefficient log 2.
Both variable overlaps of the symmetric frame lie in [1/t,1].
Bounding the two exponential remainders with a common denominator
keeps their leading terms and yields a finite bound at every size.
-/

namespace Distinctions

private theorem loss_bound {z L D : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (hl : -Real.log z ≤ L) (hd : L < D) :
    z ^ ((2:ℝ) - 1/D) ≤ z^2 * (1 - Real.log z/(D-L)) := by
  have hn := Real.log_nonpos hz.le hz1
  have h0 : 0 < D := by linarith
  have hd' := sub_pos.mpr hd
  have hk : 0 ≤ 1 - Real.log z/(D-L) := by
    have h := div_nonpos_of_nonpos_of_nonneg hn hd'.le
    linarith
  rw [Real.rpow_sub hz, Real.rpow_two, Real.rpow_def_of_pos hz, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hk)
  field_simp
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [mul_nonneg (neg_nonneg.mpr hn) (sub_nonneg.mpr hl)]

private theorem comparison_at_log_bound (t : ℝ) (ht : 2 ≤ t)
    (D : ℝ) (hd : D = 2*Real.log t+(t-1)*Real.log 2+1) :
    t^2 * ((1/t) ^ ((2:ℝ) - 1/D)) +
      4*t * ((Real.sqrt ((t-1)/(2*t))) ^ ((2:ℝ) - 1/D)) < 2*t := by
  have h0 : 0 < t := by linarith
  have h1 : 0 < t-1 := by linarith
  have ltpos := Real.log_pos (show 1 < t by linarith)
  have hL : Real.log t < D := by
    have h := mul_pos h1 (Real.log_pos (show (1:ℝ) < 2 by norm_num))
    linarith
  have hL' := sub_pos.mpr hL
  let b := Real.sqrt ((t-1)/(2*t))
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb2 : b^2 = (t-1)/(2*t) := Real.sq_sqrt (by positivity)
  have hb1 : b ≤ 1 := by
    have h : (t-1)/(2*t) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith
  have hab : 1/t ≤ b := by
    have h : 1/4 ≤ (t-1)/(2*t) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact le_trans (one_div_le_one_div_of_le (by norm_num) ht) (by nlinarith)
  have ha : t^2 * ((1/t) ^ ((2:ℝ) - 1/D)) ≤ 1 + Real.log t/(D-Real.log t) := by
    have h := loss_bound (z:=1/t) (by positivity) (hab.trans hb1)
      (by rw [one_div, Real.log_inv, neg_neg]) hL
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg t)).trans_eq ?_
    rw [one_div,Real.log_inv]
    field_simp
    ring
  have hcost : 4*t * (b^((2:ℝ)-1/D)) ≤ 2*(t-1)*(1-Real.log b/(D-Real.log t)) := by
    have hlog := Real.log_le_log (by positivity) hab
    rw [one_div,Real.log_inv] at hlog
    have h := loss_bound hb hb1 (by linarith only [hlog]) hL
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*t)).trans_eq ?_
    rw [hb2]
    field_simp
    ring
  have hlog : -2*(t-1)*Real.log b < (t-1)*Real.log 2 + 1 := by
    have hne : t/(t-1) ≠ 1 := by
      intro he
      have := (div_eq_iff h1.ne').mp he
      linarith
    have h := Real.log_lt_sub_one_of_pos (by positivity) hne
    rw [Real.log_div h0.ne' h1.ne'] at h
    have h' := (lt_div_iff₀ h1).mp (lt_sub_iff_add_lt.mp h)
    unfold b
    rw [Real.log_sqrt (by positivity),Real.log_div h1.ne' (by positivity),
      Real.log_mul (by norm_num) h0.ne']
    linarith only [h']
  refine lt_of_le_of_lt (add_le_add ha hcost) ?_
  field_simp
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith only [hd,hlog]

theorem critical_log_bound (q : ℕ) (hq : 1 ≤ q) :
    critical q < 2 - 1/(2*Real.log (2*(q:ℝ))+(2*(q:ℝ)-1)*Real.log 2+1) := by
  let t : ℝ := 2*q
  let D := 2*Real.log t+(t-1)*Real.log 2+1
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ht : 2 ≤ t := by unfold t; linarith
  have h0 : 0 < t := by linarith
  have h1 : 0 < t-1 := by linarith
  have hb : 0 < (t-1)/(2*t) := by positivity
  have hd : 1 < D := by
    have h := mul_pos h1 (Real.log_pos (show (1:ℝ) < 2 by norm_num))
    unfold D
    linarith [Real.log_pos (show 1 < t by linarith)]
  have hp : 0 < 2-1/D := sub_pos.mpr ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  obtain ⟨x,y,hu,he⟩ := symmetric_configuration q (2-1/D) (1/t) (Real.sqrt ((t-1)/(2*t)))
    (by positivity) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hb.le]; field_simp; ring_nf; simp)
  apply critical_lt_of_better hp x y hu
  have h := comparison_at_log_bound t ht D rfl
  rw [he]
  unfold t at *
  linarith only [h]

end Distinctions
