module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The price of preferring an end

Binary entropy is strictly concave even on the closed interval. Moving
both ends of a secant to the right lowers its slope. This comparison
proves the strict inequalities all the way to zero error, where a
derivative argument would have to stop.
-/

noncomputable section
namespace Distinctions.Observer.ReturnArrow
open Real Set

/-- Jensen gap, in bits, between Bernoulli parameters 2u and 2e. -/
def price (u e : ℝ) :=
  (binEntropy (u + e) - (binEntropy (2*u) + binEntropy (2*e))/2) / log 2

theorem diagonal (e : ℝ) : price e e = 0 := by
  unfold price
  rw [← two_mul]
  ring

theorem reflect (u e : ℝ) : price (1/2-e) (1/2-u) = price u e := by
  unfold price
  rw [show 1/2-e + (1/2-u) = 1-(u+e) by ring,
    show 2*(1/2-e) = 1-2*e by ring, show 2*(1/2-u) = 1-2*u by ring]
  simp only [binEntropy_one_sub]
  ring

theorem continuous_price (e : ℝ) : Continuous (fun u => price u e) := by
  unfold price
  fun_prop

theorem rising {e x y : ℝ} (he : 0 ≤ e) (hx : e ≤ x) (lt : x < y) (hy : y ≤ 1/2) :
    price x e < price y e := by
  have a : x+e ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have b : y+e ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have c : 2*x ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have d : 2*y ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have first := strictConcave_binEntropy.secant_strict_mono a b d
    (by linarith) (by linarith) (by linarith)
  have second : (binEntropy (2*y) - binEntropy (2*x)) / (2*y - 2*x) ≤
      (binEntropy (2*y) - binEntropy (x+e)) / (2*y - (x+e)) := by
    rcases hx.eq_or_lt with h | h
    · rw [h, ← two_mul]
    have key := strictConcave_binEntropy.secant_strict_mono d a c
      (by linarith) (by linarith) (by linarith)
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← neg_div_neg_eq
      (binEntropy (2*y) - binEntropy (x+e)), neg_sub, neg_sub]
    exact key.le
  have h := second.trans_lt first
  rw [show 2*y-2*x = 2*(y-x) by ring, show y+e-(x+e) = y-x by ring,
    div_mul_eq_div_div, div_lt_div_iff_of_pos_right (sub_pos.mpr lt)] at h
  unfold price
  apply (div_lt_div_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2))).mpr
  linarith

theorem falling {u x y : ℝ} (hx : 0 ≤ x) (lt : x < y) (hy : y ≤ u) (hu : u ≤ 1/2) :
    price u y < price u x := by
  rw [← reflect u y, ← reflect u x]
  apply rising <;> linarith

/-- A cap on the error gives the most favorable possible price. -/
theorem envelope {e ε b u : ℝ} (he : 0 ≤ e) (herr : e ≤ ε)
    (hε : ε ≤ b) (hb : b ≤ u) (hu : u ≤ 1/2) : price b ε ≤ price u e := by
  apply le_trans (b := price b e)
  · rcases herr.eq_or_lt with h | h
    · rw [h]
    exact (falling he h hε (hb.trans hu)).le
  rcases hb.eq_or_lt with h | h
  · rw [h]
  exact (rising he (herr.trans hε) h hu).le

theorem threshold {ε a c : ℝ} (he : 0 ≤ ε) (ha : ε < a) (hmax : a ≤ 1/2)
    (hc : 0 ≤ c) (low : c < price a ε) :
    ∃! b, b ∈ Ico ε a ∧ price b ε = c := by
  have hi := intermediate_value_Icc ha.le (continuous_price ε).continuousOn
  obtain ⟨b, ⟨h₁,h₂⟩, eq⟩ := hi (show c ∈ Icc (price ε ε) (price a ε) from
    ⟨by rw [diagonal]; exact hc, low.le⟩)
  have hb : b < a := lt_of_le_of_ne h₂ (fun h => by subst b; exact low.ne eq.symm)
  refine ⟨b, ⟨⟨h₁,hb⟩,eq⟩, ?_⟩
  rintro d ⟨⟨hd,ha'⟩,hd'⟩
  rcases lt_trichotomy d b with h|h|h
  · exact False.elim ((rising he hd h (h₂.trans hmax)).ne (hd'.trans eq.symm))
  · exact h
  · exact False.elim ((rising he h₁ h (ha'.le.trans hmax)).ne (eq.trans hd'.symm))

theorem exact_threshold : price (1/4) 0 = 3/4 * log (4/3) / log 2 := by
  unfold price
  rw [add_zero, mul_zero, binEntropy_zero, show 2 * (1/4 : ℝ) = 2⁻¹ by norm_num,
    binEntropy_two_inv]
  unfold binEntropy
  rw [show (1 - 1 / 4 : ℝ) = 3/4 by norm_num,
      show (1 / 4 : ℝ)⁻¹ = 2^2 by norm_num,
      show (3 / 4 : ℝ)⁻¹ = 4/3 by norm_num, log_pow]
  push_cast
  ring

end Distinctions.Observer.ReturnArrow
