module

public import Distinctions.Formation.Analytic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The giant component equation at mean degree two

The positive solution exists and is unique. The rational inequalities in
Rate now locate the actual solution, with the spurious zero root excluded.
-/

noncomputable section
namespace Distinctions.Formation.Rate
open Real Set

def Giant (a : ℝ) : Prop := 0 < a ∧ a = 1 - exp (-(2*a))

private def ratio (a : ℝ) := exp (2*a) * (1-a)

private theorem ratio_one (a : ℝ) : ratio a = 1 ↔ a = 1 - exp (-(2*a)) := by
  rw [ratio, exp_neg, mul_comm, ← eq_div_iff (exp_pos (2*a)).ne', one_div]
  constructor <;> intro h <;> linarith

theorem giant_range {a : ℝ} (h : Giant a) : a ∈ Ioo (1/2 : ℝ) 1 := by
  have hu : a < 1 := by linarith [h.2, exp_pos (-(2*a))]
  refine ⟨lt_of_not_ge fun hle => ?_, hu⟩
  have hstrict := mul_lt_mul_of_pos_right (add_one_lt_exp (show 2*a ≠ 0 by linarith [h.1]))
    (sub_pos.mpr hu)
  have he := (ratio_one a).mpr h.2
  unfold ratio at he
  nlinarith [mul_nonneg h.1.le (sub_nonneg.mpr hle)]

private theorem decreasing {a b : ℝ} (ha : 1/2 ≤ a) (ha' : a < 1) (hab : a < b) :
    ratio b < ratio a := by
  have he := mul_lt_mul_of_pos_right (add_one_lt_exp (show 2*a-2*b ≠ 0 by linarith))
    (sub_pos.mpr ha')
  have hl : 1-b < exp (2*a-2*b) * (1-a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab.le)]
  rw [exp_sub, div_mul_eq_mul_div, lt_div_iff₀ (exp_pos _), mul_comm (1-b)] at hl
  exact hl

private theorem endpoint_signs : 1 < ratio lo ∧ ratio hi < 1 := by
  have e := exp_enclosure (q := 2*lo) (by decide +kernel) (by decide +kernel)
  have f := exp_enclosure (q := 2*hi) (by decide +kernel) (by decide +kernel)
  have hl : (1:ℝ) < (expLo (2*lo) : ℝ) * (1 - (lo:ℝ)) := by exact_mod_cast giant_signs.1
  have hu : (expHi (2*hi) : ℝ) * (1 - (hi:ℝ)) < 1 := by exact_mod_cast giant_signs.2
  rw [Rat.cast_mul, Rat.cast_ofNat] at e f
  exact ⟨hl.trans_le (mul_le_mul_of_nonneg_right e.1 (by norm_num [lo])),
    (mul_le_mul_of_nonneg_right f.2 (by norm_num [hi])).trans_lt hu⟩

theorem giant_bracket {a : ℝ} (h : Giant a) : (lo : ℝ) < a ∧ a < (hi : ℝ) := by
  have r := giant_range h
  have e := (ratio_one a).mpr h.2
  have h₁ := endpoint_signs.1
  have h₂ := endpoint_signs.2
  constructor
  · refine lt_of_not_ge fun hle => ?_
    rcases hle.eq_or_lt with h' | h'
    · rw [← h', e] at h₁
      exact lt_irrefl _ h₁
    · exact not_le.mpr (decreasing r.1.le r.2 h') (e.le.trans h₁.le)
  · refine lt_of_not_ge fun hle => ?_
    rcases hle.eq_or_lt with h' | h'
    · rw [h', e] at h₂
      exact lt_irrefl _ h₂
    · exact not_le.mpr (decreasing (by norm_num [hi]) (by norm_num [hi]) h') (h₂.le.trans e.ge)

theorem giant_unique : ∃! a : ℝ, Giant a := by
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' (f := ratio)
    (show (lo:ℝ) ≤ (hi:ℝ) by norm_num [lo, hi]) (by unfold ratio; fun_prop)
    (show (1:ℝ) ∈ Icc (ratio hi) (ratio lo) from ⟨endpoint_signs.2.le, endpoint_signs.1.le⟩)
  have h : Giant a := ⟨lt_of_lt_of_le (by norm_num [lo]) ha.1, (ratio_one a).mp he⟩
  refine ⟨a, h, fun b hb => ?_⟩
  have hb' := (ratio_one b).mpr hb.2
  rcases lt_trichotomy b a with h' | h' | h'
  · exact False.elim ((decreasing (giant_range hb).1.le (giant_range hb).2 h').ne (he.trans hb'.symm))
  · exact h'
  · exact False.elim ((decreasing (giant_range h).1.le (giant_range h).2 h').ne (hb'.trans he.symm))

end Distinctions.Formation.Rate
