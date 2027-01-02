module

public import Spacetime.D25Drift
public import Spacetime.Triangles

/-! G35 Flux §2. A finite joint flow with arbitrary memory. For matrix
charges use a real Hilbert space and express each successor in the
incoming frame. The charge identity is assumed, stationarity is tested
only on the second moment. -/
@[expose] public section
namespace G35.Flow
open Finset
open scoped RealInnerProductSpace
variable {I J H : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem row (w : J → ℝ) (x : H) (y : J → H)
    (mean : ∑ j, w j • y j = (∑ j, w j) • x) :
    ∑ j, w j*‖y j-x‖^2 = (∑ j, w j*‖y j‖^2) - (∑ j, w j)*‖x‖^2 := by
  have g := congrArg (fun z => ⟪z,x⟫) mean
  simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at g
  calc
    _ = ∑ j, (w j*‖y j‖^2 + w j*‖x‖^2 - 2*(w j*⟪y j,x⟫)) := by
      apply sum_congr rfl
      intro j _
      rw [norm_sub_sq_real]
      ring
    _ = _ := by rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,g]; ring

theorem matched (w : I → J → ℝ) (x : I → H) (y : I → J → H)
    (pos : ∀ i j, 0 ≤ w i j)
    (mean : ∀ i, ∑ j, w i j • y i j = (∑ j, w i j) • x i)
    (steady : (∑ i, ∑ j, w i j*‖y i j‖^2) ≤ ∑ i, (∑ j, w i j)*‖x i‖^2)
    (i : I) (j : J) (edge : 0 < w i j) : y i j = x i := by
  have nn (a : I) (b : J) := mul_nonneg (pos a b) (sq_nonneg ‖y a b-x a‖)
  have z : ∑ a, ∑ b, w a b*‖y a b-x a‖^2 ≤ 0 := by
    simp_rw [fun a => row (w a) (x a) (y a) (mean a)]
    rw [sum_sub_distrib]
    exact sub_nonpos.mpr steady
  have h := (single_le_sum (f := fun b => w i b*‖y i b-x i‖^2)
    (fun b _ => nn i b) (mem_univ j)).trans
      ((single_le_sum (f := fun a => ∑ b, w a b*‖y a b-x a‖^2)
      (fun a _ => sum_nonneg fun b _ => nn a b) (mem_univ i)).trans z)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (le_antisymm h (nn i j))).resolve_left edge.ne')))

theorem fallback (p a b : ℝ) (hp : 0 < p) (law : a = p*b + (1-p)*a) : b = a := by
  apply mul_left_cancel₀ hp.ne'
  linarith

theorem changing_branch : (0:ℝ) = 1/2*1 + 1/2*(-1) ∧ (1:ℝ) ≠ 0 := by norm_num
end G35.Flow
