module

public import Distinctions.Observer.WitnessExample

@[expose] public section

namespace Distinctions.Observer.Witness.Example
open Matrix
noncomputable section

def erase (R : M) := (2:ℝ)⁻¹ • (R + C*R*C)

theorem stable (R : M) (h : Com C R) : erase R = R := by
  unfold Com at h
  rw [erase,h,mul_assoc,c.sq,mul_one]
  ext i j
  simp
  ring

theorem forget : erase D = 0 := by
  have h : C*D = -(D*C) := cd
  rw [erase,h,neg_mul,mul_assoc,c.sq,mul_one,add_neg_cancel,smul_zero]

theorem trace_erase (R Y : M) : (erase R * Y).trace = (R * erase Y).trace := by
  rw [erase,erase,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,
    trace_smul,trace_smul,trace_add,trace_add,mul_assoc C R C,
    mul_assoc C (R*C) Y,trace_mul_comm C, mul_assoc R C Y, ← mul_assoc R (C*Y) C]

theorem preserves (R : M) (h : State R) : State (erase R) := by
  constructor
  · have p := h.1.mul_mul_conjTranspose_same C
    rw [c.sym.eq] at p
    exact positive_scale (h.1.add p) _ (by norm_num)
  · have e := trace_erase R 1
    rw [mul_one, stable 1 (by unfold Com; simp), mul_one, h.2] at e
    exact e

theorem three_survive (R : M) :
    (erase R * A).trace = (R*A).trace ∧ (erase R * B).trace = (R*B).trace ∧
    (erase R * C).trace = (R*C).trace := by
  rw [trace_erase,trace_erase,trace_erase,stable A (Eq.symm ac),stable B (Eq.symm bc),stable C rfl]
  exact ⟨rfl,rfl,rfl⟩

theorem blocks {R : M} (sym : R.IsHermitian)
    (zero : ∀ Y, pair.model.Span Y → (R*Y).trace = 0) :
    R 0 0 = 0 ∧ R 1 1 = 0 ∧ R 2 2 = 0 ∧ R 3 3 = 0 ∧
    R 0 1 = 0 ∧ R 1 0 = 0 ∧ R 2 3 = 0 ∧ R 3 2 = 0 := by
  have e := zero 1 .one
  have f := zero A (.g false)
  have g := zero B (.g true)
  have h := zero C (.l false)
  have k := zero (A*C) (.gl false false)
  have l := zero (B*C) (.gl true false)
  have z (i j : Fin 4) : R i j = R j i := by
    have t := congrArg (fun W : M => W j i) sym.eq
    simpa using t
  rw [mul_one] at e
  norm_num [A,B,C,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] at e f g h k l
  simp only [show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl] at e f g h k l
  have z₁ := z 0 1
  have z₂ := z 2 3
  clear zero z sym
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem disappears {R : M} (sym : R.IsHermitian)
    (zero : ∀ Y, pair.model.Span Y → (R*Y).trace = 0) : erase R = 0 := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈⟩ := blocks sym zero
  have cdiag : C = diagonal ![1,1,-1,-1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [C,Matrix.diagonal_apply]
  rw [erase,cdiag]
  ext i j
  rw [smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> norm_num [e₁,e₂,e₅,e₆] <;> assumption

theorem same_after_one {X Y : M} (hx : State X) (hy : State Y) (agree : pair.Agree X Y) :
    erase X = erase Y := by
  have e := disappears (hx.1.1.sub hy.1.1)
    (fun Z h => by rw [sub_mul,trace_sub,agree Z h,sub_self])
  rw [erase, mul_sub, sub_mul, show X - Y + (C*X*C-C*Y*C) =
    X+C*X*C-(Y+C*Y*C) by abel, smul_sub, sub_eq_zero] at e
  exact e

end
end Distinctions.Observer.Witness.Example
