module

public import Distinctions.Observer.FirstConverse

@[expose] public section

/-!
# Moving a shared plane to the frame of a history

Each chosen vector is the first column of an explicit unitary.
The coefficient matrix must move contragrediently to the write.
In particular the two orders of a pair use adjoint cross matrices.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open Matrix FirstCorner FirstDecision FiniteMatrixQuantum Real

def frame (u : Bool → ℂ) : Mat := Matrix.of fun i j =>
  if j then (if i then star (u false) else -star (u true)) else u i

theorem frame_unit {u : Bool → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (frame u)ᴴ * frame u = 1 ∧ frame u * (frame u)ᴴ = 1 := by
  simp [dotProduct,Fintype.sum_bool] at hu
  constructor <;> ext i j <;> cases i <;> cases j <;>
    simp [frame,mul_apply,Fintype.sum_bool,one_apply] <;>
    first | ring1 | linear_combination hu

theorem first_col (U : Write) (u : Bool → ℂ) (a : Word) :
    (U * frame u) a false = (U *ᵥ u) a := by
  simp [frame,mul_apply,mulVec,dotProduct]

theorem orth {U : Write} {P : Mat} (hu : Uᴴ * U = 1) (hp : Pᴴ * P = 1) :
    (U * P)ᴴ * (U * P) = 1 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,hp]

theorem vec_unit {P : Mat} (hp : P*Pᴴ = 1) {u : Bool → ℂ} (hu : star u ⬝ᵥ u = 1) :
    star (Pᴴ *ᵥ u) ⬝ᵥ (Pᴴ *ᵥ u) = 1 := by
  rw [← transfer,conjTranspose_conjTranspose,hp,one_mulVec,hu]

theorem vec_same (U : Write) {P : Mat} (hp : P*Pᴴ = 1) (x : Bool → ℂ) :
    (U * P) *ᵥ (Pᴴ *ᵥ x) = U *ᵥ x := by
  rw [mulVec_mulVec,Matrix.mul_assoc,hp,Matrix.mul_one]

variable {K : Type} [Fintype K]

theorem spin_mass {P : Mat} (hp : P*Pᴴ = 1) (X : Coeff K) :
    ((Pᴴ*X)*(Pᴴ*X)ᴴ).trace = (X*Xᴴ).trace := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,hp,Matrix.one_mul]

theorem preserve_inner {P Q : Mat} (hp : P*Pᴴ = 1) (hq : Q*Qᴴ = 1)
    (X Y : Coeff K) :
    (Y*Xᴴ).trace = ((Qᴴ*P) * ((Pᴴ*Y)*(Qᴴ*X)ᴴ)).trace := by
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Qᴴ P Pᴴ,hp,Matrix.mul_one,trace_mul_comm _ Q,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hq,Matrix.one_mul]

theorem swap_unit {P Q : Mat} (hp : Pᴴ*P = 1) (hq : Q*Qᴴ = 1) :
    (Qᴴ*P)ᴴ*(Qᴴ*P) = 1 := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Q,
    hq,Matrix.one_mul,hp]

end Distinctions.Observer.FirstRows
