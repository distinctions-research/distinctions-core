module

public import Distinctions.Formation.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! # Real enclosures for the three-reading reliability law -/

noncomputable section
namespace Distinctions.Formation.Rate
open Real

def avg (f : ℝ → ℝ) := 13/25 * f (63/65) + 12/25 * f (3/5)
def phi (t : ℝ) := avg fun w => log (cosh (t*w))
def slope (t : ℝ) := avg fun w => w * tanh (t*w)

theorem hasDerivAt_phi (t : ℝ) : HasDerivAt phi (slope t) t := by
  have each (w : ℝ) : HasDerivAt (fun x => log (cosh (x*w))) (w * tanh (t*w)) t := by
    have h := (((hasDerivAt_id' t).mul_const w).cosh).log (cosh_pos _).ne'
    convert h using 1
    rw [tanh_eq_sinh_div_cosh]
    ring
  exact ((each (63/65)).const_mul (13/25)).add ((each (3/5)).const_mul (12/25))

def lowerC (x : ℚ) := (expLo x + 1 / expHi x) / 2
def upperC (x : ℚ) := (expHi x + 1 / expLo x) / 2

private theorem cosh_bounds {x : ℚ} (h : 0 ≤ x) (h' : x ≤ 2) (hp : 0 < expLo x) :
    (lowerC x : ℝ) ≤ cosh x ∧ cosh x ≤ (upperC x : ℝ) := by
  have e := exp_enclosure h h'
  have hp' : 0 < (expLo x : ℝ) := by exact_mod_cast hp
  rw [cosh_eq, exp_neg, ← one_div, lowerC, upperC]
  push_cast
  exact ⟨div_le_div_of_nonneg_right
      (add_le_add e.1 (div_le_div_of_nonneg_left zero_le_one (exp_pos _) e.2)) (by norm_num),
    div_le_div_of_nonneg_right
      (add_le_add e.2 (div_le_div_of_nonneg_left zero_le_one hp' e.1)) (by norm_num)⟩

private theorem log_cosh_bounds {x : ℚ} (h : 0 ≤ x) (h' : x ≤ 2) (hp : 0 < expLo x)
    (hl : 1 ≤ lowerC x) (hu : 1 ≤ upperC x) :
    (logLo (lowerC x) : ℝ) ≤ log (cosh x) ∧ log (cosh x) ≤ (logHi (upperC x) : ℝ) := by
  have c := cosh_bounds h h' hp
  have hp' : 0 < (lowerC x : ℝ) := by exact_mod_cast zero_lt_one.trans_le hl
  exact ⟨(log_enclosure hl).1.trans (Real.log_le_log hp' c.1),
    (Real.log_le_log (cosh_pos _) c.2).trans (log_enclosure hu).2⟩

private theorem tangent_formula (t : ℝ) : tanh t = 1 - 2 / (exp t ^ 2 + 1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  have he := exp_pos t
  field_simp
  ring

private theorem response_bounds {t w : ℚ} (h : 0 ≤ w) (ht : 0 ≤ t) (h' : t*w ≤ 2) (hp : 0 < expLo (t*w)) :
    let a := expLo (t*w)
    let b := expHi (t*w)
    ((w * (a^2-1) / (a^2+1) : ℚ) : ℝ) ≤ w * tanh ((t:ℝ)*w) ∧
    (w:ℝ) * tanh ((t:ℝ)*w) ≤ ((w * (1 - 2 / (b^2+1)) : ℚ) : ℝ) := by
  intro a b
  have hw : 0 ≤ (w:ℝ) := by exact_mod_cast h
  have ha : 0 < (a:ℝ) := by exact_mod_cast hp
  have e := exp_enclosure (q := t*w) (by positivity) h'
  rw [Rat.cast_mul] at e
  have mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      1 - 2 / (s^2+1) ≤ 1 - 2 / (t^2+1) := by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add (pow_le_pow_left₀ hs hst 2) le_rfl)
  rw [tangent_formula]
  push_cast
  have ea : (w:ℝ) * ((a:ℝ)^2 - 1) / ((a:ℝ)^2 + 1) = w * (1 - 2 / ((a:ℝ)^2+1)) := by
    rw [mul_div_assoc]
    congr 1
    field_simp
    ring
  rw [ea]
  exact ⟨mul_le_mul_of_nonneg_left (mono ha.le e.1) hw,
    mul_le_mul_of_nonneg_left (mono (exp_pos _).le e.2) hw⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem phi_enclosure :
    (phiLo : ℝ) ≤ phi tilt ∧ phi tilt ≤ (phiHi : ℝ) := by
  have u := log_cosh_bounds (x := tilt * (63/65)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have v := log_cosh_bounds (x := tilt * (3/5)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold phiLo phiHi average phi avg
  push_cast at u v ⊢
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left u.1 (by norm_num))
      (mul_le_mul_of_nonneg_left v.1 (by norm_num))
  · exact add_le_add (mul_le_mul_of_nonneg_left u.2 (by norm_num))
      (mul_le_mul_of_nonneg_left v.2 (by norm_num))

theorem slope_enclosure :
    (mLo : ℝ) ≤ slope tilt ∧ slope tilt ≤ (mHi : ℝ) := by
  have u := response_bounds (t := tilt) (w := 63/65) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have v := response_bounds (t := tilt) (w := 3/5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold mLo mHi average slope avg
  push_cast at u v ⊢
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left u.1 (by norm_num))
      (mul_le_mul_of_nonneg_left v.1 (by norm_num))
  · exact add_le_add (mul_le_mul_of_nonneg_left u.2 (by norm_num))
      (mul_le_mul_of_nonneg_left v.2 (by norm_num))


private def leftTilt : ℚ := 529/1000
private def leftSlope := average fun w =>
  let b := expHi (leftTilt*w)
  w * (1 - 2 / (b^2 + 1))

theorem left_slope : slope (529/1000) ≤ 3264/10000 := by
  have u := response_bounds (t := leftTilt) (w := 63/65) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have v := response_bounds (t := leftTilt) (w := 3/5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have h : slope leftTilt ≤ (leftSlope : ℝ) := by
    unfold leftSlope average slope avg
    push_cast at u v ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left u.2 (by norm_num))
      (mul_le_mul_of_nonneg_left v.2 (by norm_num))
  rw [show (leftTilt : ℝ) = 529/1000 by norm_num [leftTilt]] at h
  have h₁ : leftSlope ≤ 3264/10000 := by decide +kernel
  exact h.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr h₁)

theorem slope_continuous : Continuous slope := by
  unfold slope avg
  simp_rw [tanh_eq_sinh_div_cosh]
  fun_prop (disch := intro x; exact (cosh_pos _).ne')

theorem slope_strict : StrictMono slope := by
  intro s t h
  have each {w : ℝ} (hw : 0 < w) : w * tanh (s*w) < w * tanh (t*w) := by
    rw [tangent_formula, tangent_formula]
    apply mul_lt_mul_of_pos_left _ hw
    apply sub_lt_sub_left
    refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
    exact add_lt_add_right (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right h hw)) (exp_pos _).le (by decide : (2:ℕ) ≠ 0)) _
  exact add_lt_add (mul_lt_mul_of_pos_left (each (by norm_num : (0:ℝ) < 63/65))
    (by norm_num : (0:ℝ) < 13/25)) (mul_lt_mul_of_pos_left
      (each (by norm_num : (0:ℝ) < 3/5)) (by norm_num : (0:ℝ) < 12/25))

end Distinctions.Formation.Rate
