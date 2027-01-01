module

public import Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
Entropy lower bounds. After division by z, the error of the supporting
polynomial has an elementary derivative. It vanishes at both 0 and 1,
and its derivative has just one possible sign change in (0,1).
-/

noncomputable section
namespace Distinctions

theorem rpow_tangent (z p : ℝ) (hz : 0 ≤ z) (hp : 0 < p) :
    z + (2-p)/2 * (-z * Real.log z) ≤ z ^ (p/2) := by
  rcases hz.eq_or_lt with hz | hz
  · rw [← hz, Real.zero_rpow (by positivity : (p / 2 : ℝ) ≠ 0)]
    simp
  let y := (p/2-1) * Real.log z
  have he : z ^ (p/2) = z * Real.exp y := by
    rw [Real.rpow_def_of_pos hz, show Real.log z * (p/2) = Real.log z + y by unfold y; ring,
      Real.exp_add, Real.exp_log hz]
  rw [he]
  calc
    _ = z*(y+1) := by unfold y; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hz.le

private def residual (u : ℝ) : ℝ :=
  u - (5/2-3*Real.log 2)*u^2 + (3/2-2*Real.log 2)*u^3 - Real.log (1+u)

private def lastFactor (u : ℝ) : ℝ :=
  6*Real.log 2 - 4 - (9/2-6*Real.log 2)*u

private def residualSlope (u : ℝ) : ℝ :=
  u*(1-u)*lastFactor u / (1+u)

private theorem residual_deriv (u : ℝ) (hu : -1 < u) :
    HasDerivAt residual (residualSlope u) u := by
  have aux : 1 + u ≠ 0 := by linarith
  have hi := hasDerivAt_id' u
  have h1 := (hi.pow 2).const_mul (5/2-3*Real.log 2)
  have h2 := (hi.pow 3).const_mul (3/2-2*Real.log 2)
  have h3 := (hi.const_add 1).log aux
  unfold residual residualSlope lastFactor
  convert (((hi.sub h1).add h2).sub h3) using 1
  field_simp
  ring

private theorem residual_mvt {a b : ℝ} (ha : -1 < a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, residual b - residual a = residualSlope c * (b-a) := by
  have hc : ContinuousOn residual (Set.Icc a b) :=
    fun x hx => (residual_deriv x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c,hc',hd⟩ := exists_hasDerivAt_eq_slope residual residualSlope hab hc
    (fun x hx => residual_deriv x (ha.trans hx.1))
  exact ⟨c,hc',(eq_div_iff (sub_pos.mpr hab).ne').mp hd |>.symm⟩

private theorem residual_nonneg (u : ℝ) (hl : -1 < u) (hr : u ≤ 1) :
    0 ≤ residual u := by
  have h0 : residual 0 = 0 := by simp [residual]
  have h1 : residual 1 = 0 := by unfold residual; rw [show (1:ℝ)+1=2 by norm_num]; ring
  have dec : Antitone lastFactor := by
    intro a b hab
    have h : 0 ≤ 9/2-6*Real.log 2 := by linarith [Real.log_two_lt_d9]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hab h) _
  have at_zero : 0 ≤ lastFactor 0 := by unfold lastFactor; linarith [Real.log_two_gt_d9]
  rcases lt_trichotomy u 0 with hn | hz | hp
  · obtain ⟨c,⟨ca,cb⟩,hc⟩ := residual_mvt hl hn
    have hs : residualSlope c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg cb.le (by linarith))
          (at_zero.trans (dec cb.le))) (by linarith)
    linarith only [mul_nonpos_of_nonpos_of_nonneg hs (sub_pos.mpr hn).le,h0,hc]
  · rw [hz,h0]
  · rcases le_total 0 (lastFactor u) with he | he
    · obtain ⟨c,⟨ca,cb⟩,hc⟩ := residual_mvt (by norm_num : (-1:ℝ)<0) hp
      have hs : 0 ≤ residualSlope c :=
        div_nonneg (mul_nonneg (mul_nonneg ca.le (by linarith)) (he.trans (dec cb.le)))
          (by linarith)
      linarith only [mul_nonneg hs (sub_pos.mpr hp).le,h0,hc]
    · rcases hr.eq_or_lt with e | lt
      · rw [e,h1]
      obtain ⟨c,⟨ca,cb⟩,hc⟩ := residual_mvt hl lt
      have hs : residualSlope c ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp.trans ca).le (by linarith))
            ((dec ca.le).trans he)) (by linarith)
      linarith only [mul_nonpos_of_nonpos_of_nonneg hs (sub_pos.mpr lt).le,h1,hc]

theorem entropy_scalar (u : ℝ) (hl : -1 ≤ u) (hr : u ≤ 1) :
    (1-u^2)*(Real.log 2/2-(1-Real.log 2)*u/2+(3/4-Real.log 2)*u^2) ≤
    -((1+u)/2) * Real.log ((1+u)/2) := by
  rcases hl.eq_or_lt with e | lt
  · rw [←e]; norm_num
  rw [Real.log_div (by linarith : 1+u ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  have h := mul_nonneg (show 0 ≤ (1+u)/2 by linarith) (residual_nonneg u lt hr)
  unfold residual at h
  linarith only [h]

end Distinctions
