module

public import Transverse

@[expose] public section

/-! Rational part of the planar tie argument, after reduction to the entropy
bounds. All decimals in the mathematical note are rationals here. -/
namespace Distinctions

def Regime (m k : ℝ) : Prop :=
  (m = 7 ∧ k = 23 / 5) ∨ (9 ≤ m ∧ k = 797/1000 * (m-1))

private theorem quadratic_pos {A B C t : ℝ} (ha : 0 < A) (hd : B^2 < 4*A*C) :
    0 < A*t^2 + B*t + C := by
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*A by positivity)
  linarith only [hd, sq_nonneg (2*A*t+B)]

private theorem small_poly {m k : ℝ} (reg : Regime m k) (t : ℝ) :
    0 < (452/1000 + 73/1000*k)*t^2 +
      (87/1000*k - 113/1000*m - 838/1000)*t +
      (806/1000*m-k-345375/1000000) := by
  rcases reg with ⟨rfl, rfl⟩ | ⟨hm, rfl⟩
  · apply quadratic_pos <;> norm_num
  · apply quadratic_pos
    · linarith
    · have hpos : 0 ≤ (m-9)^2 := sq_nonneg _
      linarith only [hm, hpos]

private theorem lower_linear {m k z t : ℝ} (reg : Regime m k)
    (ht : 0 < t) (ht' : t < 6/5) (hz : 0 ≤ z) (hz' : z ≤ 1) (hzt : 1-t ≤ z) :
    t*k*(1-(4/25-73/1000*z)*min t 1) <
      693/1000*t*(m-t) - 307/1000*min t (1/8) + 113/1000*t*(m-4*t)*z := by
  have hmk : 0 < k := by rcases reg with ⟨rfl, rfl⟩ | ⟨hm,rfl⟩ <;> linarith
  rcases le_total t 1 with h|h
  · rw [min_eq_left h]
    have hj : min t (1/8) ≤ t*(9/8-t) := by
      rcases le_total t (1/8) with e|e
      · rw [min_eq_left e]
        nlinarith only [e, ht]
      · rw [min_eq_right e]
        nlinarith only [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h)]
    have hc : 0 ≤ 113/1000*(m-4*t) - 73/1000*k*t := by
      have hk := mul_le_of_le_one_right hmk.le h
      rcases reg with ⟨m7,k7⟩ | ⟨hm,hk'⟩ <;> linarith
    have hz0 := mul_nonneg (mul_nonneg ht.le hc) (sub_nonneg.mpr hzt)
    have hq := mul_pos ht (small_poly reg t)
    linarith only [hj,hz0,hq]
  · rw [min_eq_right h]
    have hzero : 0 < 693/1000*(m-6/5)-307/8000-k*(1-4/25) := by
      rcases reg with ⟨m7,k7⟩|⟨hm,hk'⟩ <;> linarith
    have hone : 0 < 693/1000*(m-6/5)-307/8000 + 113/1000*(m-24/5) -
        k*(1-4/25+73/1000) := by
      rcases reg with ⟨m7,k7⟩|⟨hm,hk'⟩ <;> linarith
    have hL : 0 < 693/1000*(m-t)-307/8000 + 113/1000*(m-4*t)*z -
        k*(1-4/25+73/1000*z) := by
      linarith only [ht', mul_nonneg (sub_nonneg.mpr ht'.le) hz,
        mul_nonneg hzero.le (sub_nonneg.mpr hz'), mul_nonneg hone.le hz]
    linarith only [mul_pos ht hL,h,min_le_right t (1/8)]

/-- Concentration of a possible tie. The two analytic inequalities hLin and hQuad
are premises. The second is only required when t < 6/5. -/
theorem tie_concentration {m k t z H δ : ℝ} (reg : Regime m k)
    (ht : 0 < t) (ht2 : t ≤ m/2) (hz : 0 ≤ z) (hz' : z ≤ 1) (hzt : 1-t ≤ z)
    (hd : δ ≤ 1) (hS : H < k*δ)
    (hLin : 693/1000*t*(m-t) - 307/8000 ≤ H)
    (hQuad : t < 6/5 → 693/1000*t*(m-t) - 307/1000*min t (1/8) +
      113/1000*t*(m-4*t)*z ≤ H) :
    t < 6/5 ∧ t*(1-(4/25-73/1000*z)*min t 1) < δ := by
  have hk : 0 < k := by rcases reg with ⟨rfl,rfl⟩|⟨_,rfl⟩ <;> linarith
  have ht' : t < 6/5 := by
    by_contra! hs
    have hinc := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ m-t-6/5 by linarith)
    have lt := hS.trans_le (mul_le_of_le_one_right hk.le hd)
    rcases reg with ⟨m7,k7⟩|⟨hm,hk'⟩ <;> linarith
  refine ⟨ht', ?_⟩
  apply lt_of_mul_lt_mul_left _ hk.le
  linarith only [lower_linear reg ht ht' hz hz' hzt, hQuad ht', hS]

end Distinctions
