module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Two independent arms need not be identical

The wrong order of two distinct letters comes from adding the
two parity amplitudes. Independent arms multiply their normalized
traces. Keep the two traces distinct when completing the square.
-/

noncomputable section
namespace Distinctions.Observer.Encounter

def error (z w : ℂ) : ℝ := (1+(z*w).re)/2
def price (d : ℝ) : ℝ := d - d^2/4

theorem coordinates {z : ℂ} {d : ℝ} (h : ‖z - (d:ℂ)‖ ≤ 1-d) :
    (z.re-d)^2 + z.im^2 ≤ (1-d)^2 := by
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm,Complex.normSq_apply] at e
  simpa [sq] using e

theorem closer {z : ℂ} {c d : ℝ} (h : ‖z - (d:ℂ)‖ ≤ 1-d) (hc : c ≤ d) :
    ‖z - (c:ℂ)‖ ≤ 1-c := by
  have e := norm_add_le (z - (d:ℂ)) ((d:ℂ)-(c:ℂ))
  rw [sub_add_sub_cancel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hc)] at e
  linarith

/-- The remainder is exact on the two boundary circles. -/
theorem different_arms {z w : ℂ} {d : ℝ}
    (hz : ‖z - (d:ℂ)‖ ≤ 1-d) (hw : ‖w - (d:ℂ)‖ ≤ 1-d) :
    price d + ((z.re+w.re-d)^2 + (z.im-w.im)^2)/4 ≤ error z w := by
  unfold price error
  rw [Complex.mul_re]
  linarith only [coordinates hz,coordinates hw]

theorem common_bound {z w : ℂ} {d : ℝ}
    (hz : ‖z - (d:ℂ)‖ ≤ 1-d) (hw : ‖w - (d:ℂ)‖ ≤ 1-d) :
    price d ≤ error z w := by
  exact le_trans (le_add_of_nonneg_right (by positivity)) (different_arms hz hw)

theorem equality {z w : ℂ} {d : ℝ}
    (hz : ‖z - (d:ℂ)‖ ≤ 1-d) (hw : ‖w - (d:ℂ)‖ ≤ 1-d)
    (he : error z w = price d) : z.re+w.re=d ∧ z.im=w.im := by
  have h := different_arms hz hw
  rw [he] at h
  have ha : (z.re+w.re-d)^2 = 0 := by nlinarith [sq_nonneg (z.im-w.im)]
  have hb : (z.im-w.im)^2 = 0 := by nlinarith [sq_nonneg (z.re+w.re-d)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha),sub_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩

/-- For a large invisible fraction the constraint on the real
part gives a sharper lower bound, realized at the left endpoints. -/
theorem large_fraction {z w : ℂ} {d : ℝ} (hd : 2/3 ≤ d)
    (hz : ‖z - (d:ℂ)‖ ≤ 1-d) (hw : ‖w - (d:ℂ)‖ ≤ 1-d) :
    error (↑(2*d-1) : ℂ) (↑(2*d-1) : ℂ) ≤ error z w := by
  have side (u : ℂ) (hu : ‖u - (d:ℂ)‖ ≤ 1-d) : 2*d-1 ≤ u.re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hu)).1
    simp at h
    linarith
  have sq := pow_le_pow_left₀ (by linarith : 0 ≤ 3*d-2)
    (show 3*d-2 ≤ z.re+w.re-d by linarith [side z hz,side w hw]) 2
  apply le_trans _ (different_arms hz hw)
  simp only [error,price,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [sq_nonneg (z.im-w.im)]

theorem five_rates (b : ℝ) :
    error ⟨b,1-b⟩ ⟨b,1-b⟩ = b ∧
    error ⟨b,3/4-b⟩ ⟨b,3/4-b⟩ = 7/32+3*b/4 := by
  simp only [error,Complex.mul_re]
  constructor <;> ring

theorem six_rates (b r : ℝ) :
    error ⟨b-r,1-b-r⟩ ⟨b-r,1-b-r⟩ = b+r-2*b*r ∧
    error ⟨b-r,3/4-b⟩ ⟨b-r,3/4-b⟩ = 7/32+3*b/4-b*r+r^2/2 := by
  simp only [error,Complex.mul_re]
  constructor <;> ring

end Distinctions.Observer.Encounter
