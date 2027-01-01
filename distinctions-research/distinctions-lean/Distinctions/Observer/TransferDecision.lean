module

public import Distinctions.Observer.TransferBound
public import Distinctions.Observer.TransferUnitary
public import Distinctions.Physics.SpeedHelstrom
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# A simultaneous bound for all readouts and all decoders

The best decision can be made by a projection. This removes the
projective restriction from both the recovery bound and the odd
dimension obstruction. The two experiments share the first collision.
They do not assume a joint reading and recovery.
-/

noncomputable section
namespace Distinctions.Observer.Transfer

open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]

def Test (P : Box I) : Prop := P.PosSemidef ∧ (1-P).PosSemidef

theorem test_of_sharp {P : Box I} (h : Sharp P) : Test P := by
  have aux (Q : Box I) (hq : Sharp Q) : Q.PosSemidef := by
    simpa only [hq.adjoint,hq.twice] using posSemidef_conjTranspose_mul_self Q
  exact ⟨aux P h,aux _ h.other⟩

def sign (P : Box I) := P+P-1

theorem binary {P : Box I} (h : Test P) : Binary (sign P) := by
  constructor
  · rw [sign,add_sub_cancel]
    exact h.1.add h.1
  · rw [show 1 - sign P = (1-P)+(1-P) by unfold sign; abel]
    exact h.2.add h.2

theorem projector {W : Box I} (h : Reflection W) :
    ∃ P : Box I, Sharp P ∧ sign P = W := by
  refine ⟨(2:ℂ)⁻¹ • (1+W),⟨?_,?_⟩,?_⟩
  · rw [conjTranspose_smul,conjTranspose_add,conjTranspose_one,h.hermitian.eq]
    simp
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_one,h.sq]
    module
  · unfold sign
    module

omit [DecidableEq I] in
theorem output_hermitian (A : J → Box I) : (output A).IsHermitian := by
  simp [IsHermitian,output,conjTranspose_sum]

theorem trace_score {A D : J → Box I} (ha : Complete A) (hd : Complete D)
    (P : Box I) : mean (output A - output D) (sign P) =
      2 * (Fintype.card I : ℝ) - 2 * (weight A (1-P) + weight D P) := by
  have hu (Z : Box I) : mean (output A - output D) Z = weight A Z - weight D Z := by
    rw [mean,trace_mul_comm,Matrix.mul_sub,trace_sub,Complex.sub_re]
    rfl
  have hp : weight A (1-P) = weight A 1 - weight A P := by
    rw [weight,Matrix.sub_mul,trace_sub,Complex.sub_re]
    rfl
  rw [sign,mean_sub,mean_add,hu,hu,hp,total_weight ha,total_weight hd]
  ring

theorem best {A D : J → Box I} (ha : Complete A) (hd : Complete D) :
    ∃ P, Sharp P ∧ ∀ Q, Test Q → miss A D P ≤ miss A D Q := by
  obtain ⟨⟨W,hw,he⟩,h⟩ :=
    Physics.spectral_optimum ((output_hermitian A).sub (output_hermitian D))
  obtain ⟨P,hp,rfl⟩ := projector hw
  refine ⟨P,hp,?_⟩
  intro Q hq
  have hm := (h _ (binary hq)).trans_eq he.symm
  rw [trace_score ha hd,trace_score ha hd] at hm
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def success (A D : J → Box I) (P : Box I) := 1 - miss A D P

def frontier (p : ℝ) := (1 + Real.sqrt (2-2*p))^2/4

theorem upper [Nonempty I] {U : Box (Bool × I)} (hu : Uᴴ * U = 1)
    {P : Box I} (hp : Test P) {B : L → Box I} (hb : Complete B) :
    bell (blocks U false) (blocks U true) B ≤
      frontier (success (blocks U false) (blocks U true) P) := by
  have ha := complete_blocks hu false
  have hd := complete_blocks hu true
  obtain ⟨Q,hq,hm⟩ := best ha hd
  apply (tradeoff ha hd hb hq (balanced_blocks (mul_eq_one_comm.mp hu))).trans
  unfold frontier success
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (by linarith [hm P hp]))

theorem odd_miss {U : Box (Bool × I)} (hu : Uᴴ * U = 1) {P : Box I}
    (hp : Test P) (ho : Odd (Fintype.card I)) :
    1 / (2 * Fintype.card I : ℝ) ≤ miss (blocks U false) (blocks U true) P := by
  obtain ⟨Q,hq,hm⟩ := best (complete_blocks hu false) (complete_blocks hu true)
  exact (div_le_div_of_nonneg_right (odd_error hu hq ho) (by positivity)).trans (hm P hp)

end Distinctions.Observer.Transfer
