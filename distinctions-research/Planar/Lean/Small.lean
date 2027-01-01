module

public import Concentration

@[expose] public section

/-! Exclusion of arbitrarily small transverse spread by the quadratic
correction to the entropy estimate. -/

namespace Distinctions

theorem small_excluded {m k t z H D : ℝ} (reg : Regime m k)
    (ht : 0 < t) (hz : 1-t ≤ z) (hd : D ≤ t) (hH : H < k*D)
    (hQ : t < 6/5 → 693/1000*t*(m-t) - 307/1000*min t (1/8) +
      113/1000*t*(m-4*t)*z ≤ H) : 1/100 < t := by
  by_contra! hh
  have hm : 7 ≤ m := by rcases reg with ⟨hm,_⟩ | ⟨hm,_⟩ <;> linarith
  have hk : 0 < k := by rcases reg with ⟨_,e⟩ | ⟨h9,e⟩ <;> linarith
  have ha := mul_nonneg (show 0 ≤ m-4*t by linarith only [hm, hh])
    (show 0 ≤ z - 99/100 by linarith only [hh, hz])
  have hlow : k ≤ 693/1000*(m-t)-307/1000+113/1000*(m-4*t)*z := by
    rcases reg with ⟨rfl,rfl⟩ | ⟨h9,rfl⟩ <;> linarith
  have hQ' := hQ (by linarith only [hh])
  linarith only [hH, hQ', min_le_left t (1/8), mul_le_mul_of_nonneg_left hlow ht.le,
    mul_le_mul_of_nonneg_left hd hk.le]

end Distinctions
