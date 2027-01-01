module

public import Distinctions.Observer.EncounterLoanRoot
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A pair of occupied loan directions

The two matrices are minus i times the off-diagonal and diagonal
Pauli involutions. Their square and fourth roots are defined by
the real normalization in the root lemma. The whole sequence acts
as the requested sign on every amplitude in the pair.
-/

noncomputable section
namespace Distinctions.Observer.EncounterLoan
open Matrix Complex

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def turnX : Mat := !![0,-I;-I,0]
def turnZ : Mat := !![-I,0;0,I]

theorem square_x : turnX * turnX = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnX,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem square_z : turnZ * turnZ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

def turn (a : Mat) (h : a * a = -1) : Matˣ :=
  ⟨a,-a,by rw [mul_neg,h,neg_neg],by rw [neg_mul,h,neg_neg]⟩

abbrev X := turn turnX square_x
abbrev Z := turn turnZ square_z

theorem angle (a : Mat) (h : a*a = -1) : Angle (turn a h) 0 :=
  ⟨by change a + -a = _; rw [add_neg_cancel,zero_smul],le_rfl⟩

theorem anticommute : X * Z = -(Z * X) := by
  apply Units.ext
  change turnX * turnZ = -(turnZ * turnX)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnX,turnZ,Matrix.mul_apply,Fin.sum_univ_two]

def sequence (a b q : Bool) : Matˣ :=
  commutator X Z (angle _ _) (angle _ _) a b q

theorem endpoint (a b q : Bool) :
    sequence a b q = if q && !(a || b) then -1 else 1 :=
  loan X Z _ _ anticommute a b q

def Unitary (u : Matˣ) := star (u : Mat) = (↑u⁻¹ : Mat)

theorem unitary_x : Unitary X := by
  change star turnX = -turnX
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnX,Matrix.star_apply]

theorem unitary_z : Unitary Z := by
  change star turnZ = -turnZ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnZ,Matrix.star_apply]

theorem unitary_half {u : Matˣ} {c : ℝ} (hu : Unitary u) (h : Angle u c) :
    Unitary (half h) := by
  change star (root u c) = root u⁻¹ c
  unfold Unitary at hu
  rw [root,root,star_smul,star_trivial,star_add,star_one,hu]

theorem primitives :
    Unitary (half (angle _ square_z)) ∧ Unitary (half (half_angle (angle _ square_x))) :=
  ⟨unitary_half unitary_z _,unitary_half (unitary_half unitary_x _) _⟩

end Distinctions.Observer.EncounterLoan
