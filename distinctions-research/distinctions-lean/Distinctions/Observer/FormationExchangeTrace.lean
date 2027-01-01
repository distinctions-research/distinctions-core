module

public import Distinctions.Observer.FormationExchangeCensus

@[expose] public section

/-!
# Weight of the conclusive test

Traces count fixed strings of the four-spin permutation matrices.
Weights are normalized on the selected outgoing arm modes.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open Matrix

theorem tr_one : trace (1 : Op) = 16 := by
  norm_num [trace_one,Index,Arm,Fintype.card_prod]

theorem tr_permutations :
    trace A = 8 ∧ trace B = 8 ∧ trace (A*B) = 4 ∧ trace W = 4 ∧
    trace (A*W) = 2 ∧ trace (B*W) = 2 ∧ trace (A*B*W) = 4 := by
  simp only [A,B,W,trace,diag_apply,mul_assoc,left]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [pull]

theorem tr_R : trace R = 3 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := tr_permutations
  simp only [R,both,mul_add,add_mul,mul_sub,sub_mul,one_mul,mul_one,
    trace_smul,smul_eq_mul,trace_add,trace_sub,a,b,c,d,e,f,g,tr_one]
  norm_num

theorem tr_F : trace F = 6 := by
  obtain ⟨_,_,_,d,_,_,g⟩ := tr_permutations
  rw [paired,trace_sub,trace_smul,trace_smul,trace_add,d,g,tr_one]
  norm_num

/-- Three out of sixteen outgoing configurations are conclusive.
Those configurations contain half of all one-parent weight. -/
theorem yield_eq :
    trace R / trace (1 : Op) = 3/16 ∧
    trace (R*F*R) / trace F = 1/2 := by
  rw [odd,projection,tr_R,tr_F,tr_one]
  norm_num

/-- The test also gives the entire eigenvalue-one space of the one-parent effect. -/
theorem spectral : R = (2:ℂ) • (F*F) - F := by
  have hf : Fᴴ = F := by simp [F,effect]
  have hr : F*R = R := by
    have h := congrArg Matrix.conjTranspose odd
    simpa only [conjTranspose_mul,hf,adjR] using h
  have ha : A*B*(A*B) = 1 := by
    rw [← mul_assoc,mul_assoc A B A,AB,← mul_assoc,AA,one_mul,BB]
  have hd : oneSinglet = (2:ℂ)⁻¹ • (1 - A*B) := by
    simp only [oneSinglet,add_mul,mul_add,sub_mul,mul_sub,one_mul,mul_one]
    module
  have h : (F-R)*(F-R) = (2:ℂ)⁻¹ • (F-R) := by
    rw [split,add_sub_cancel_left,hd]
    simp only [smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one,ha]
    module
  rw [sub_mul,mul_sub,mul_sub,odd,projection,hr] at h
  apply sub_eq_zero.mp
  calc
    _ = (-2:ℂ) • ((F*F-R)-(R-R) - (2:ℂ)⁻¹ • (F-R)) := by module
    _ = 0 := by rw [h,sub_self,smul_zero]

theorem certain (V : Op) : F*V = V ↔ R*V = V := by
  constructor
  · intro h
    rw [spectral,sub_mul,smul_mul_assoc,mul_assoc,h,h]
    module
  · intro h
    have : F*R = R := by
      have e := congrArg Matrix.conjTranspose odd
      simpa [adjR,F,effect] using e
    rw [← h,← mul_assoc,this]

end Distinctions.Observer.FormationExchange
