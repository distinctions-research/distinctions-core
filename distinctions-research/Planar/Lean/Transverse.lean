import Basic

/-!
# From the concentrated tie estimate to a transverse gap

The hypotheses use doubled unit vectors. Write (a,b) for their sum, (±c,u)
for the exceptional vector, D for the total axial deficit of all remaining
vectors, and t for the total squared transverse projections. All inequalities
below are polynomial apart from min and absolute value. In particular, the
proof keeps the extra factor of t needed at small spread.
-/

namespace Distinctions

/-- A rational tangent estimate, valid even with .073 in place of .075. -/
private theorem tangent_bound {c e : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (he : e ≤ 4/25 - 73/1000*c^2) :
    e * (1 + (1+c)^2 + 12/5*(1+c)) < 1 := by
  have h := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 1 + (1+c)^2 + 12/5*(1+c) by positivity)
  have hsq : 0 ≤ (c - 13/20)^2 * (5840*c^2 + 33288*c + 53703) := by positivity
  linarith only [h, hsq, hc1]

/-- The small-spread correction. If t ≤ 1 we divide both sides by t,
and if t ≥ 1 we only need to compare tR with R. -/
theorem corrected_spread {t U R e : ℝ} (ht : 0 < t) (hU : 0 ≤ U)
    (hR : 0 ≤ R) (h : U + t * R < t * e * min t 1) :
    U + R < t * e := by
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_left h1] at h
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [h, mul_le_mul_of_nonneg_right h1 hU]
  · rw [min_eq_right h1] at h
    linarith only [h, mul_le_mul_of_nonneg_right h1 hR]

/-- Division-free version of the transverse Cauchy estimate. -/
private theorem transverse_cauchy {t u L b D e : ℝ} (ht : 0 < t) (hL : 0 < L)
    (hD : L*D ≤ t-u^2)
    (htrans : L^2 * b^2 + (t-u^2) < t * (e*L^2))
    (he : e * (1 + L^2 + 12/5*L) < 1) :
    12/5*D < (b-u)^2 := by
  by_contra! hbad
  have hh : L * (b-u)^2 ≤ 12/5 * (t-u^2) := by
    linarith only [hD, mul_le_mul_of_nonneg_left hbad hL.le]
  have hsq : 0 ≤ L * (12/5*L*b - (u-b))^2 := by positivity
  have hprod := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 + 12/5 * L by positivity)
  have hupper : L^2 * u^2 ≤ (1 + 12/5*L) * (L^2*b^2 + (t-u^2)) := by
    linarith only [hsq, hprod]
  have hcon : L^2 * t ≤ (1 + L^2 + 12/5*L) * (L^2*b^2 + (t-u^2)) := by
    linarith only [hupper, sq_nonneg (L^2*b)]
  have lower := mul_lt_mul_of_pos_left htrans
    (show 0 < 1 + L^2 + 12/5*L by positivity)
  have upper := mul_lt_mul_of_pos_left he (show 0 < t*L^2 by positivity)
  linarith only [hcon, lower, upper]

/-- The large-spread branch uses a weighted square rather than bounds
on the square roots of the two coordinates. -/
private theorem large_spread {t c u b D : ℝ} (hc : 0 ≤ c) (ht : t < 6/5)
    (htc : 1 + c ≤ t) (hu : c^2 + u^2 = 1)
    (hD : (1+c)*D ≤ t-u^2) (hb : b^2 < 1 - 21/25*t) :
    12/5 * D < (b-u)^2 := by
  have hc2 : c ≤ 1/5 := by linarith only [ht, htc]
  have aux : 12/5 * (t - u^2) < (1+c)*(u^2/2 + 21/25*t - 1) := by
    have ht1 := mul_le_mul_of_nonneg_right ht.le
      (show 0 ≤ 12/5 - 21/25*(1+c) by linarith only [hc2])
    have hcSq := mul_le_mul_of_nonneg_left hc2 hc
    have hcCu := mul_le_mul_of_nonneg_left hc2 (sq_nonneg c)
    have hu' := congrArg (fun x : ℝ => c*x) hu
    dsimp only at hu'
    linarith only [ht1, hcSq, hcCu, hu, hu', hc2]
  have hsq : u^2/2 + 21/25*t - 1 < (b-u)^2 := by
    linarith only [hb, sq_nonneg (u - 2*b)]
  have hL : 0 < 1+c := by positivity
  apply lt_of_mul_lt_mul_left _ hL.le
  linarith only [hD, aux, mul_lt_mul_of_pos_left hsq hL]

/-- The geometric input for deleting two lines. The parameter e can be
chosen as .16 − .075 c², or anywhere up to .16 − .073 c². The first
conclusion ensures that the remaining even sum of signs must vanish. -/
theorem transverse_gap {c u t D a b e : ℝ} (hc : 0 ≤ c) (hu : c^2 + u^2 = 1)
    (ht0 : 0 < t) (ht : t < 6/5) (hD0 : 0 ≤ D) (hD : (1+c)*D ≤ t-u^2)
    (ha : c - D ≤ |a|) (he : e ≤ 4/25 - 73/1000*c^2)
    (hcon : a^2 + b^2 < 1 - t + t*e*min t 1) :
    |a| + c + D < 2 ∧ 12/5 * D < (b-u)^2 := by
  have hc1 : c ≤ 1 := by
    linarith only [hu, sq_nonneg u, sq_nonneg (c-1)]
  have hL : 0 < 1+c := by positivity
  have hL2 := sq_pos_of_pos hL
  have he0 : e ≤ 4/25 := by linarith only [he, sq_nonneg c]
  have hcoarse : a^2 + b^2 < 1 - 21/25*t := by
    have hp := mul_le_mul_of_nonneg_left he0
      (show 0 ≤ t * min t 1 by positivity)
    linarith only [hp, hcon, mul_le_mul_of_nonneg_left (min_le_right t 1) ht0.le]
  have hax : |a| < 1 - 21/50*t := by
    apply lt_of_pow_lt_pow_left₀ 2 (by linarith only [ht])
    rw [sq_abs]
    linarith only [hcoarse, sq_nonneg b, sq_nonneg t]
  rcases lt_or_ge t (1+c) with h | h
  · have hlo : 1+c-t ≤ (1+c)*|a| := by
      linarith only [hD, hu, mul_le_mul_of_nonneg_left ha hL.le]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr h.le) hlo 2
    rw [mul_pow, sq_abs] at hs
    have hu' := congrArg (fun x : ℝ => t*x) hu
    dsimp only at hu'
    have hR : 0 ≤ t-u^2 := (mul_nonneg hL.le hD0).trans hD
    have htrans : (1+c)^2 * b^2 + (t-u^2) < t * (e*(1+c)^2) := by
      apply corrected_spread ht0 (by positivity) hR
      linarith only [hs, hu', mul_lt_mul_of_pos_left hcon hL2]
    refine ⟨?_, transverse_cauchy ht0 hL hD htrans (tangent_bound hc hc1 he)⟩
    have hd : D < t*e*(1+c) := by
      apply lt_of_mul_lt_mul_left _ hL.le
      linarith only [hD, htrans, sq_nonneg ((1+c)*b)]
    have he1 : e*(1+c) ≤ 8/25 := by
      linarith only [mul_le_mul_of_nonneg_right he0 hL.le, hc1]
    linarith only [hax, hc1, ht0, hd, mul_le_mul_of_nonneg_left he1 ht0.le]
  · have hb : b^2 < 1 - 21/25*t := by linarith only [hcoarse, sq_nonneg a]
    refine ⟨?_, large_spread hc ht h hu hD hb⟩
    have hc2 : c < 1/5 := by linarith only [ht, h]
    have hu2 : 24/25 ≤ u^2 := by
      linarith only [hu, pow_le_pow_left₀ hc hc2.le 2]
    linarith only [hax, ht, h, hc, hD, hu2, mul_nonneg hc hD0]

/-- The bound on the two coordinates forces the even integer sum to vanish. -/
theorem balanced_signs {a c D : ℝ} (h : |a| + c + D < 2)
    (k : ℤ) (hk : |2 * (k : ℝ)| ≤ |a| + c + D) : k = 0 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (lt_of_le_of_lt hk h)
  have hl' : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith only [hl])
  have hu' : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith only [hu])
  omega

end Distinctions
