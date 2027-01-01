module

public import Distinctions.Observer.TransferRotation
public import Distinctions.Physics.Tensor

@[expose] public section

/-!
# Exact saturation on every positive even carrier dimension

Separate one binary factor by a basis permutation. The unused factor
passes through unchanged, even when it is entangled with a reference.
Its dimension multiplies the decision weights once and the trace
scores twice, exactly canceling the two normalizations.
-/

noncomputable section
namespace Distinctions.Observer.Transfer.Spectator

open Matrix Physics
open scoped Kronecker

variable {X I J : Type} [DecidableEq J]

def extend (e : I ≃ X × J) (A : Box X) : Box I :=
  (A ⊗ₖ (1 : Box J)).submatrix e e

theorem adjoint (e : I ≃ X × J) (A : Box X) :
    (extend e A)ᴴ = extend e Aᴴ := by
  unfold extend
  rw [conjTranspose_submatrix,adjoint_tensor,conjTranspose_one]

theorem add (e : I ≃ X × J) (A B : Box X) :
    extend e (A+B) = extend e A + extend e B := by
  unfold extend
  rw [add_kronecker]
  rfl

theorem sub (e : I ≃ X × J) (A B : Box X) :
    extend e (A-B) = extend e A - extend e B := by
  unfold extend
  rw [tensor_sub_left]
  rfl

variable [DecidableEq I] [DecidableEq X]

theorem identity (e : I ≃ X × J) : extend e 1 = 1 := by
  rw [extend,one_kronecker_one,submatrix_one_equiv]

variable [Fintype I] [Fintype X] [Fintype J]

omit [DecidableEq I] [DecidableEq X] in
theorem mul (e : I ≃ X × J) (A B : Box X) :
    extend e A * extend e B = extend e (A*B) := by
  unfold extend
  rw [submatrix_mul_equiv,← mul_kronecker_mul,Matrix.one_mul]

omit [DecidableEq I] [DecidableEq X] in
theorem scaled (e : I ≃ X × J) (A : Box X) :
    (extend e A).trace = A.trace * Fintype.card J := by
  rw [← trace_one,←trace_kronecker]
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

variable (e : I ≃ Bool × J)

omit [DecidableEq I] in
theorem test (A : Bool → Box Bool) (P : Box Bool) :
    weight (fun y => extend e (A y)) (extend e P) = weight A P * Fintype.card J := by
  rw [weight,weight,output,output,Fintype.sum_bool,Fintype.sum_bool]
  simp only [adjoint,mul,←add,scaled,Complex.mul_re,Complex.natCast_im,
    Complex.natCast_re,mul_zero,sub_zero]

def pass (_ : Unit) : Box I := 1

omit [DecidableEq J] [Fintype J] in
theorem pass_complete : Complete (pass (I := I)) := by simp [Complete,pass]

theorem work (A : Bool → Box Bool) :
    score (fun y => extend e (A y)) pass = score A Rotation.decoder * (Fintype.card J : ℝ)^2 := by
  simp only [score,pass,Rotation.decoder,Matrix.one_mul,scaled,norm_mul,Complex.norm_natCast,
    mul_pow,Finset.sum_mul]

def regroup : Bool × I ≃ (Bool × Bool) × J :=
  ((Equiv.refl Bool).prodCongr e).trans (Equiv.prodAssoc Bool Bool J).symm

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem reblock (U : Box (Bool × Bool)) (x : Bool) :
    blocks (extend (regroup e) U) x = fun y => extend e (blocks U x y) := by
  rfl

theorem transported [Nonempty J] (U : Box (Bool × Bool)) (P : Box Bool) :
    let W := extend (regroup e) U
    miss (blocks W false) (blocks W true) (extend e P) =
      miss (blocks U false) (blocks U true) P ∧
    bell (blocks W false) (blocks W true) pass =
      bell (blocks U false) (blocks U true) Rotation.decoder := by
  have h : (Fintype.card I : ℝ) = Fintype.card Bool * (Fintype.card J : ℝ) := by
    rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  have hn : (Fintype.card J : ℝ) ≠ 0 := by positivity
  dsimp only
  rw [reblock,reblock,miss,miss,bell,bell,work,work,
    show (1:Box I) - extend e P = extend e (1-P) by rw [sub,identity],
    test,test,h]
  constructor <;> field_simp <;> ring

include e in
theorem witness [Nonempty J] (p : ℝ) (hl : 1/2 ≤ p) (hu : p ≤ 1) :
    ∃ (U : Box (Bool × I)) (P : Box I), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Sharp P ∧ Complete (pass (I := I)) ∧
      miss (blocks U false) (blocks U true) P = 1-p ∧
      bell (blocks U false) (blocks U true) pass = (1+Real.sqrt (2-2*p))^2/4 := by
  obtain ⟨U,h₁,h₂,hP,_,hm,hb⟩ := Rotation.boundary p hl hu
  have ht := transported e U (Rotation.guess false)
  refine ⟨extend (regroup e) U,extend e (Rotation.guess false),?_,?_,?_,pass_complete,
    ht.1.trans hm,ht.2.trans hb⟩
  · rw [adjoint,mul,h₁,identity]
  · rw [adjoint,mul,h₂,identity]
  · exact ⟨by rw [adjoint,hP.adjoint],by rw [mul,hP.twice]⟩

omit [DecidableEq J] [Fintype J] in
/-- A positive even cardinality suffices. No tensor factor is required
as part of the given carrier description. -/
theorem boundary (I : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    (he : Even (Fintype.card I)) (p : ℝ) (hl : 1/2 ≤ p) (hu : p ≤ 1) :
    ∃ (U : Box (Bool × I)) (P : Box I), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Sharp P ∧ Complete (pass (I := I)) ∧
      miss (blocks U false) (blocks U true) P = 1-p ∧
      bell (blocks U false) (blocks U true) pass = (1+Real.sqrt (2-2*p))^2/4 := by
  obtain ⟨m,hm⟩ := he
  have hi := Fintype.card_pos (α := I)
  have h : Fintype.card I = Fintype.card (Bool × Fin m) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,two_mul,hm]
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  exact witness (Fintype.equivOfCardEq h) p hl hu

end Distinctions.Observer.Transfer.Spectator
