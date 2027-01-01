module

public import Distinctions.Formation.AnalyticTilt
public import Distinctions.Formation.AnalyticGiant
public import Distinctions.Formation.Launch

@[expose] public section

/-!
# Directly certifying the variational price in How a System Forms §§13–18

A tangent to log cosh controls the supremum over the entire unbounded
half-line. This eliminates both numerical optimization and an appeal to
an asymptotic coding result when bounding the variational expression.
-/

noncomputable section
namespace Distinctions.Formation.Rate
open Real Set

/-- Supporting-line inequality from two instances of 1 + u ≤ exp u. -/
theorem log_cosh_tangent (x y : ℝ) :
    log (cosh y) + (x-y) * tanh y ≤ log (cosh x) := by
  let r := log (cosh x) - log (cosh y)
  have key (a b : ℝ) :
      (a - b - r + 1) * exp b ≤ exp a / exp r := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (a - b - r)) (exp_pos b).le
    rwa [← exp_add, show a - b - r + b = a - r by ring, exp_sub] at h
  have e : (exp x + exp (-x)) / exp r = 2 * cosh y := by
    unfold r
    rw [exp_sub, exp_log (cosh_pos _), exp_log (cosh_pos _),
      show exp x + exp (-x) = 2 * cosh x by rw [cosh_eq]; ring]
    field_simp [(cosh_pos x).ne', (cosh_pos y).ne']
    ring
  have h := add_le_add (key x y) (key (-x) (-y))
  rw [← add_div, e, cosh_eq y] at h
  rw [tanh_eq_sinh_div_cosh, ← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ (cosh_pos y)]
  change (x-y) * sinh y ≤ r * cosh y
  rw [sinh_eq, cosh_eq]
  linarith only [h]

theorem phi_tangent (x y : ℝ) : phi y + (x-y)*slope y ≤ phi x := by
  unfold phi slope avg
  linarith only [log_cosh_tangent (x*(63/65)) (y*(63/65)), log_cosh_tangent (x*(3/5)) (y*(3/5))]

/-- Candidate prices in bits per part. The positive constant multiplying the
supremum in the paper is distributed over the individual candidates. -/
def prices (F : ℝ → ℝ) (α z : ℝ) : Set ℝ :=
  (fun t => (t*z - α*F t) / log 2) '' Ici (0:ℝ)

def price (F : ℝ → ℝ) (α z : ℝ) := sSup (prices F α z)

theorem prices_nonempty (F : ℝ → ℝ) (α z : ℝ) : (prices F α z).Nonempty :=
  ⟨_, 0, mem_Ici.mpr le_rfl, rfl⟩

/-- Any supporting slope v at t with α v ≥ z bounds the price from above.
Keeping the two terms separate also yields equality at exact contact. -/
theorem tangent_bounds {F : ℝ → ℝ} {α z t v : ℝ} (ha : 0 ≤ α) (ht : 0 ≤ t)
    (h : ∀ s, F t + (s-t)*v ≤ F s) (hz : z ≤ α*v) :
    BddAbove (prices F α z) ∧ t*z ≤ price F α z * log 2 + α*F t ∧
      price F α z * log 2 ≤ α*(t*v - F t) := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have upper : ∀ r ∈ prices F α z, r ≤ α*(t*v - F t) / log 2 := by
    rintro _ ⟨s, hs, rfl⟩
    apply div_le_div_of_nonneg_right _ hl.le
    linarith only [mul_le_mul_of_nonneg_left (h s) ha, mul_le_mul_of_nonneg_left hz (mem_Ici.mp hs)]
  have hb : BddAbove (prices F α z) := ⟨_,upper⟩
  refine ⟨hb, ?_, (le_div_iff₀ hl).mp (csSup_le (prices_nonempty _ _ _) upper)⟩
  exact sub_le_iff_le_add.mp ((div_le_iff₀ hl).mp (le_csSup hb ⟨t, ht, rfl⟩))

theorem price_at_contact {α t : ℝ} (ha : 0 ≤ α) (ht : 0 ≤ t) :
    price phi α (α*slope t) = α * (t*slope t - phi t) / log 2 := by
  have h := tangent_bounds (z := α*slope t) ha ht (fun s => phi_tangent s t) le_rfl
  apply (eq_div_iff (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne').mpr
  linarith only [h.2.1,h.2.2]

/-- Bounds from a single positive tilt are sufficient for the paper's interval. -/
theorem critical_price {α z : ℝ} (ha : Giant α)
    (hz : 26039/100000 < z ∧ z < 26046/100000) :
    960/10000 < price phi α z ∧ price phi α z < 962/10000 := by
  have hα := giant_bracket ha
  have hL := log_enclosure (show (1:ℚ) ≤ 2 by decide +kernel)
  rw [Rat.cast_ofNat] at hL
  have h₁ : (26048:ℝ)/100000 < (lo:ℝ)*(mLo:ℝ) := by
    have hh := construction_bound
    unfold achievedOverlap at hh
    simpa using (Rat.cast_lt (K := ℝ)).mpr hh
  have ha' : 0 < (lo:ℝ) := by norm_num [lo]
  have hm : 0 ≤ (mLo:ℝ) := by
    exact le_of_not_gt fun h => not_le.mpr (mul_neg_of_pos_of_neg ha' h)
      (le_trans (by norm_num) h₁.le)
  have h₂ : z ≤ α * slope tilt :=
    (show z ≤ (lo:ℝ)*(mLo:ℝ) by linarith only [hz.2,h₁]).trans
      (mul_le_mul hα.1.le slope_enclosure.1 hm ha.1.le)
  have b := tangent_bounds ha.1.le (show 0 ≤ (tilt:ℝ) by norm_num [tilt])
    (fun s => phi_tangent s tilt) h₂
  have et : (tilt : ℝ) = 53/100 := by norm_num [tilt]
  apply rate_bracket ⟨hα.1.le,hα.2.le⟩ hL phi_enclosure slope_enclosure hz
  · rw [← et]
    exact b.2.1
  · intro _
    rw [← et]
    exact b.2.2

theorem strict_tangent {x y : ℝ} (hne : x ≠ y) :
    phi y + (x-y) * slope y < phi x := by
  let m := (x+y)/2
  have h : 0 < (x-m)*(slope m - slope y) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos_of_neg_of_neg (by unfold m; linarith)
        (sub_neg.mpr (slope_strict (by unfold m; linarith)))
    · exact mul_pos (by unfold m; linarith)
        (sub_pos.mpr (slope_strict (by unfold m; linarith)))
  linarith only [h, phi_tangent m y, phi_tangent x m]

/-- There is a single maximizing tilt at contact, including the endpoint t=0. -/
theorem optimizer_iff {α t : ℝ} (ha : 0 < α) (ht : 0 ≤ t) (s : ℝ) :
    (s*(α*slope t) - α*phi s) / log 2 = price phi α (α*slope t) ↔ s = t := by
  rw [price_at_contact ha.le ht, div_left_inj' (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne']
  constructor
  · intro he
    by_contra hn
    linarith only [he, mul_lt_mul_of_pos_left (strict_tangent hn) ha]
  · intro he
    rw [he]
    ring

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem optimizer_interval {α z : ℝ} (ha : Giant α)
    (hz : 26039/100000 < z ∧ z < 26046/100000) :
    ∃ t ∈ Ioo (529/1000 : ℝ) (53/100), z = α*slope t ∧
      ∀ s, (s*z-α*phi s)/log 2 = price phi α z ↔ s = t := by
  obtain ⟨hal,hau⟩ := giant_bracket ha
  norm_num [lo,hi] at hal hau
  have hl : α*slope (529/1000) < z := by
    linarith only [hz.1, mul_le_mul_of_nonneg_left left_slope ha.1.le, hau]
  have hu : z < α*slope (53/100) := by
    have h : (326916:ℝ)/1000000 ≤ slope tilt := le_trans
      (by simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : 326916/1000000 ≤ mLo))
      slope_enclosure.1
    rw [show (tilt:ℝ) = 53/100 by norm_num [tilt]] at h
    linarith only [hz.2, mul_le_mul_of_nonneg_left h ha.1.le, hal]
  obtain ⟨t, ⟨ht,ht'⟩, he⟩ := intermediate_value_Icc
    (show (529/1000 : ℝ) ≤ 53/100 by norm_num)
    (continuous_const.mul slope_continuous).continuousOn (show z ∈ Icc _ _ from ⟨hl.le,hu.le⟩)
  change α*slope t = z at he
  refine ⟨t, ⟨ht.lt_of_ne ?_, ht'.lt_of_ne ?_⟩,he.symm,?_⟩
  · intro hEq; subst t
    exact hl.ne he
  · intro hEq; subst t
    exact hu.ne he.symm
  · rw [← he]
    exact optimizer_iff ha.1 (by linarith)

private theorem tilt_intervals :
    (8965941:ℝ)/100000000 ≤ phi (53/100) ∧ phi (53/100) ≤ 8965942/100000000 ∧
    slope (53/100) ≤ 32691666/100000000 ∧
    (69314718:ℝ)/100000000 ≤ log 2 ∧ log 2 ≤ 69314719/100000000 := by
  have h := log_enclosure (show (1:ℚ) ≤ 2 by decide +kernel)
  rw [Rat.cast_ofNat] at h
  rw [← show (tilt:ℝ) = 53/100 by norm_num [tilt]]
  refine ⟨le_trans ?_ phi_enclosure.1, phi_enclosure.2.trans ?_,
    slope_enclosure.2.trans ?_, le_trans ?_ h.1, h.2.trans ?_⟩
  · simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : 8965941/100000000 ≤ phiLo)
  · simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : phiHi ≤ 8965942/100000000)
  · simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : mHi ≤ 32691666/100000000)
  · simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : 69314718/100000000 ≤ logLo 2)
  · simpa using (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : logHi 2 ≤ 69314719/100000000)

/-- The narrower interval follows from the original launch bracket alone.
Use the tangent at 0.53 only over the last 0.001 of possible tilt. -/
theorem refined_price {α z : ℝ} (ha : Giant α)
    (hz : 26039/100000 < z ∧ z < 26046/100000) :
    960319/10000000 < price phi α z ∧ price phi α z < 960869/10000000 := by
  obtain ⟨t,⟨ht,ht'⟩,he,hm⟩ := optimizer_interval ha hz
  obtain ⟨hal,hau⟩ := giant_bracket ha
  norm_num [lo,hi] at hal hau
  obtain ⟨fl,fu,du,ll,lu⟩ := tilt_intervals
  have hL : 0 < log 2 := Real.log_pos (by norm_num)
  have hlt : z ≤ α*slope (53/100) := he.trans_le
    (mul_le_mul_of_nonneg_left (slope_strict ht').le ha.1.le)
  have b := tangent_bounds ha.1.le (show (0:ℝ) ≤ 53/100 by norm_num)
    (fun s => phi_tangent s (53/100)) hlt
  constructor
  · refine lt_of_mul_lt_mul_right ?_ hL.le
    linarith only [b.2.1, hz.1, lu, hau, mul_le_mul_of_nonneg_left fu ha.1.le]
  · rw [← (hm t).mpr rfl, div_lt_iff₀ hL]
    have hupper : t*z - α*phi t ≤
        529/1000*z - α*phi (53/100) + 1/1000*(α*slope (53/100)) := by
      linarith only [mul_le_mul_of_nonneg_left (phi_tangent t (53/100)) ha.1.le,
        mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hlt)]
    linarith only [hupper, hz.2, ll, hal, hau, mul_le_mul_of_nonneg_left fl ha.1.le,
      mul_le_mul_of_nonneg_left du ha.1.le]

theorem price_of_critical_curve {g : ℝ → ℝ} {e z α : ℝ} (ha : Giant α)
    (hc : Barrier.CriticalCurve g e) (hz : 0 ≤ z) (hinit : g 0 = z ^ 2) :
    960319/10000000 < price phi α z ∧ price phi α z < 960869/10000000 :=
  refined_price ha (Barrier.launch_bracket hc hz hinit)

/-- The launch interval controls the uncertainty in the price. Compare
the objectives at the two optimizing tilts via their supporting lines. -/
theorem price_sensitivity {α x y : ℝ} (ha : Giant α)
    (hx : 26039/100000 < x ∧ x < 26046/100000)
    (hy : 26039/100000 < y ∧ y < 26046/100000) (hxy : x < y) :
    529/1000 * (y-x) / log 2 < price phi α y - price phi α x ∧
      price phi α y - price phi α x < 53/100 * (y-x) / log 2 := by
  obtain ⟨s, ⟨hs,_⟩, he, hm⟩ := optimizer_interval ha hx
  obtain ⟨t, ⟨_,ht⟩, hf, hn⟩ := optimizer_interval ha hy
  have hL : 0 < log 2 := Real.log_pos (by norm_num)
  rw [← (hm s).mpr rfl, ← (hn t).mpr rfl, ← sub_div,
    div_lt_div_iff_of_pos_right hL, div_lt_div_iff_of_pos_right hL, he, hf]
  rw [he, hf] at hxy
  constructor
  · linarith only [mul_lt_mul_of_pos_right hs (sub_pos.mpr hxy),
      mul_le_mul_of_nonneg_left (phi_tangent s t) ha.1.le]
  · linarith only [mul_lt_mul_of_pos_right ht (sub_pos.mpr hxy),
      mul_le_mul_of_nonneg_left (phi_tangent t s) ha.1.le]

/-- Any enclosure covering every launch value in the original interval
must have width greater than 0.0000534. This does not assert that every
launch in the interval is realized by a critical orbit. -/
theorem uniform_width {α a b : ℝ} (ha : Giant α)
    (h : ∀ z : ℝ, 26039/100000 < z ∧ z < 26046/100000 →
      a ≤ price phi α z ∧ price phi α z ≤ b) :
    534/10000000 < b - a := by
  have hx : 26039/100000 < (26039001:ℝ)/100000000 ∧
      (26039001:ℝ)/100000000 < 26046/100000 := by norm_num
  have hy : 26039/100000 < (26045999:ℝ)/100000000 ∧
      (26045999:ℝ)/100000000 < 26046/100000 := by norm_num
  refine lt_of_lt_of_le ?_ (sub_le_sub (h _ hy).2 (h _ hx).1)
  refine lt_trans ?_ (price_sensitivity ha hx hy (by norm_num)).1
  rw [lt_div_iff₀ (Real.log_pos (show (1:ℝ) < 2 by norm_num))]
  linarith only [tilt_intervals.2.2.2.2]

end Distinctions.Formation.Rate
