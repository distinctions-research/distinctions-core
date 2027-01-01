module

public import Distinctions.Blind.Doublet
public import Distinctions.Blind.Archive
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# The qubit doublet chart and its repeated overlap

The normalized amplitudes below give actual joint densities on pairs
of binary alphabets. The complex overlap of archive vectors is real
on this chart. It is distinct from the transition probability.
-/
noncomputable section
namespace Distinctions.Blind
open Matrix FiniteMatrixQuantum

abbrev Axis := Fin 4 → ℝ
def dot (r s : Axis) := ∑ i, r i * s i
def UnitAxis (r : Axis) : Prop := dot r r = 1

theorem dot_four (r s : Axis) :
    dot r s = r 0 * s 0 + r 1 * s 1 + r 2 * s 2 + r 3 * s 3 := by
  simp [dot, Fin.sum_univ_succ]
  ring

def quat (r : Axis) : Qubit :=
  !![⟨r 0,r 1⟩,⟨r 2,r 3⟩; ⟨-r 2,r 3⟩,⟨r 0,-r 1⟩]

theorem quat_det (r : Axis) : (quat r).det = (dot r r : ℂ) := by
  apply Complex.ext <;> simp [quat,Matrix.det_fin_two,dot_four] <;> ring

theorem quat_adjoint (r : Axis) : (quat r)ᴴ = (quat r).adjugate := by
  rw [adjugate_fin_two]
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;> simp [quat,Complex.star_def]

theorem quat_unit {r : Axis} (hr : UnitAxis r) : (quat r)ᴴ * quat r = 1 := by
  rw [quat_adjoint,adjugate_mul,quat_det,show dot r r = 1 from hr]
  simp

theorem quat_inner (r s : Axis) : trace ((quat r)ᴴ * quat s) = 2 * (dot r s : ℂ) := by
  apply Complex.ext <;>
    simp [quat,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def,dot_four] <;>
    ring

def scale : ℂ := ↑(Real.sqrt 2 / 2)
def letter (r : Axis) := scale • quat r

theorem star_scale : star scale = scale := by simp [scale,Complex.star_def]

theorem scale_square : scale * scale = 1/2 := by
  have h : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1:ℝ) / 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  unfold scale
  rw [← Complex.ofReal_mul,h]
  simp

theorem scale_ne : scale ≠ 0 := by
  intro hz
  have h := scale_square
  rw [hz] at h
  norm_num at h

theorem letter_inner (r s : Axis) : trace ((letter r)ᴴ * letter s) = (dot r s : ℂ) := by
  rw [letter,letter,conjTranspose_smul,star_scale,Matrix.smul_mul, Matrix.mul_smul,
    smul_smul,scale_square,trace_smul,smul_eq_mul,quat_inner]
  ring

theorem mixed_normalized : trace mixed = 1 := by
  simp [mixed,trace_smul,trace_one]

theorem letter_grams {r : Axis} (hr : UnitAxis r) :
    letter r * (letter r)ᴴ = mixed ∧ (letter r)ᴴ * letter r = mixed := by
  simp only [letter,conjTranspose_smul,star_scale,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,scale_square,quat_unit hr,mul_eq_one_comm.mp (quat_unit hr),mixed,and_self]

theorem archive_blind {r : Axis} (hr : UnitAxis r) (L : ℕ) :
    Density (joint (copies L (letter r))) ∧
    partialTrace (joint (copies L (letter r))) = copies L mixed ∧
    second (joint (copies L (letter r))) = (copies L mixed)ᵀ := by
  obtain ⟨ha,hb⟩ := letter_grams hr
  refine ⟨copies_density L (by rw [ha,mixed_normalized]),?_⟩
  simpa only [ha,hb] using copies_marginals L (letter r)

theorem archive_overlap (L : ℕ) (r s : Axis) :
    trace ((copies L (letter r))ᴴ * copies L (letter s)) = (dot r s : ℂ)^L := by
  rw [copies_overlap,letter_inner]

end Distinctions.Blind
