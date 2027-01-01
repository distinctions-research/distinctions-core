module

public import Distinctions.Observer.FirstHistory
public import Distinctions.Observer.FirstPackingHorizon

@[expose] public section

/-!
# Changing coordinates between the reset spinors

The first column is history j's reset vector in history i's basis.
Removing an integer turn only changes the common sign of both columns.
The quarter-turn selection keeps both diagonal magnitudes large. The
two anchor histories give a determinant bound in every basis.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open FirstPacking Real Matrix

def rot (N i j : ℕ) : Mat :=
  let t := π * (phase N j - phase N i)
  Matrix.of fun b c => if b = c then (cos t : ℂ)
    else if b then (sin t : ℂ) else -(sin t : ℂ)

theorem rot_unit (N i j : ℕ) : rot N i j * (rot N i j)ᴴ = 1 := by
  let t := π * (phase N j - phase N i)
  have h : (sin t : ℂ)*(sin t : ℂ) + (cos t : ℂ)*(cos t : ℂ) = 1 := by
    rw [← sq,← sq]
    exact_mod_cast sin_sq_add_cos_sq t
  ext b c
  cases b <;> cases c <;>
    simp only [rot,of_apply,mul_apply,Fintype.sum_bool,conjTranspose_apply,
      one_apply,Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,map_neg,
      Complex.star_def,Complex.conj_ofReal,neg_mul,neg_neg,mul_neg] <;>
    first | exact h | rw [add_comm]; exact h | ring1

theorem rot_small (N i j : ℕ) : Small (rot N i j) := by
  intro b c
  cases b <;> cases c <;>
    simp only [rot,of_apply,Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,
      norm_neg,Complex.norm_real,Real.norm_eq_abs] <;>
    first | exact abs_cos_le_one _ | exact abs_sin_le_one _

theorem rot_diag {N i j : ℕ} (hi : arc i ≤ 1/4) (hj : arc j ≤ 1/4) (b : Bool) :
    1/2 ≤ ‖rot N i j b b‖ := by
  let t : ℤ := (i:ℤ) - j + ⌊(i:ℝ)*(√5-2)⌋ - ⌊(j:ℝ)*(√5-2)⌋
  have he : π * (phase N j - phase N i) = π * (arc i - arc j) + t * π := by
    unfold phase arc t Int.fract
    push_cast
    ring
  have hc : |arc i - arc j| ≤ 1/3 := by
    rw [abs_le]
    constructor <;> linarith [arc_nonneg i,arc_nonneg j]
  have hu : |π * (arc i - arc j)| ≤ π/3 := by
    rw [abs_mul,abs_of_pos pi_pos,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hc pi_pos.le
  have ht : |(-1:ℝ)^t| = 1 := by
    rw [← Real.norm_eq_abs,norm_zpow,norm_neg,norm_one,_root_.one_zpow]
  simp only [rot,Matrix.of_apply,ite_true,Complex.norm_real,Real.norm_eq_abs]
  rw [he,cos_add_int_mul_pi,abs_mul,ht,one_mul]
  have hb := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hu
  rw [cos_pi_div_three,cos_abs] at hb
  exact hb.trans (le_abs_self _)

theorem rot_sine (N i j : ℕ) :
    ‖rot N i j true false‖ = |sin (π * (phase N i - phase N j))| := by
  simp only [rot,Matrix.of_apply,Bool.true_eq_false,if_false,ite_true,Complex.norm_real,
    Real.norm_eq_abs]
  rw [← neg_sub (phase N i),mul_neg,sin_neg,abs_neg]

theorem rot_anchor (N i : ℕ) (a : Bool) :
    46/100 ≤ ‖rot N i 0 false a * rot N i 1 true a - rot N i 1 false a * rot N i 0 true a‖ := by
  have he : rot N i 0 false a * rot N i 1 true a - rot N i 1 false a * rot N i 0 true a =
      (sin (π * (phase N 1 - phase N 0)) : ℂ) := by
    rw [show π * (phase N 1 - phase N 0) =
      π * (phase N 1 - phase N i) - π * (phase N 0 - phase N i) by ring,sin_sub]
    cases a <;> simp [rot] <;> ring
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (sine (N := N) (i := 1) (j := 0)
    (by rw [FirstPacking.anchors.2]; linarith [step_bounds.2]) (by rw [FirstPacking.anchors.1]; norm_num))
  rw [FirstPacking.anchors.2,FirstPacking.anchors.1,sub_zero,abs_of_pos (by linarith [step_bounds.1] : 0 < √5-2)]
  linarith [step_bounds.1]

end Distinctions.Observer.FirstRows
