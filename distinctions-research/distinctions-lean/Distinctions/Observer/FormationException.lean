module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Why a linear bound fails in the two-eigenvalue example

The input entropy is binary. The output compares two positive eigenvalues
before and after mixing with a transposition. All untouched eigenvalues
cancel. Identifying these spectra for a given channel is a separate step.
-/

noncomputable section
namespace Distinctions.Observer.Formation

open Real Filter Topology

/-- Binary entropy in nats. -/
def binary (t : ℝ) : ℝ := -t * log t - (1-t) * log (1-t)

/-- Entropy increase after exchanging the two distinguished eigenvalues
with probability t. -/
def increase (p q t : ℝ) : ℝ :=
  p * log p + q * log q -
  ((p-(p-q)*t) * log (p-(p-q)*t) + (q+(p-q)*t) * log (q+(p-q)*t))

private theorem supporting {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y) * (1 + log y) ≤ x * log x - y * log y := by
  have hh := mul_le_mul_of_nonneg_left
    (one_sub_inv_le_log_of_pos (div_pos hx hy)) hx.le
  rw [inv_div, mul_sub, mul_div_cancel₀ _ hx.ne', log_div hx.ne' hy.ne'] at hh
  linarith

variable {p q t : ℝ}

/-- The slope stays between two explicit positive constants up to a
quarter mixture. The lower bound uses the tangent at the final spectrum,
the upper bound uses the tangent at the initial spectrum. -/
theorem increase_bounds (hq : 0 < q) (hp : q < p) (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    (p-q) * (log ((3*p+q)/4) - log ((p+3*q)/4)) * t ≤ increase p q t ∧
    increase p q t ≤ (p-q) * (log p - log q) * t := by
  have hg := mul_nonneg (sub_nonneg.mpr hp.le) ht
  have hg' := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hp.le)
  have ha : 0 < (3*p+q)/4 := by linarith
  have hb : 0 < q+(p-q)*t := by linarith
  have ha' : (3*p+q)/4 ≤ p-(p-q)*t := by linarith
  have hb' : q+(p-q)*t ≤ (p+3*q)/4 := by linarith
  have hi := ha.trans_le ha'
  unfold increase
  constructor
  · have hl := mul_le_mul_of_nonneg_left
      (sub_le_sub (log_le_log ha ha') (log_le_log hb hb')) hg
    linarith only [hl, supporting (hq.trans hp) hi, supporting hq hb]
  · linarith only [supporting hi (hq.trans hp), supporting hb hq]

theorem positive_slope (hq : 0 < q) (hp : q < p) :
    0 < (p-q) * (log ((3*p+q)/4) - log ((p+3*q)/4)) :=
  mul_pos (sub_pos.mpr hp) (sub_pos.mpr (log_lt_log (by linarith) (by linarith)))

/-- A logarithmic defect for every sufficiently small mixture. For any
fixed proposed multiplier B the binary entropy eventually exceeds B times
the entropy increase, even though the increase is strictly positive. -/
theorem no_linear_bound (hq : 0 < q) (hp : q < p) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < increase p q t ∧ B * increase p q t < binary t := by
  have hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), log t < -(B * ((p-q) * (log p - log q))) :=
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_mem_nhdsWithin, hu, hl] with t ht ht' h
  change 0 < t at ht
  obtain ⟨hmin,hmax⟩ := increase_bounds hq hp ht.le ht'.le
  refine ⟨(mul_pos (positive_slope hq hp) ht).trans_le hmin, ?_⟩
  have hg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-t by linarith)
    (log_nonpos (show 0 ≤ 1-t by linarith) (by linarith))
  unfold binary
  linarith only [hg, mul_le_mul_of_nonneg_left hmax hB, mul_lt_mul_of_pos_right h ht]

end Distinctions.Observer.Formation
