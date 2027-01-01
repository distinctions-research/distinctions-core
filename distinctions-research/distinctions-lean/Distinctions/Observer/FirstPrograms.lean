module

public import Distinctions.Observer.FirstPair
public import Distinctions.Observer.FirstPadding
public import Distinctions.Observer.FirstSliceErase
public import Distinctions.Observer.FirstDecisionFamily

@[expose] public section

/-!
# Joint erasure and a common pair of write maps

A and B are the slices of the zero and one writes on a basis of the
allowed program space. Every program is a superposition in that same
space. Privacy constrains off-diagonal blocks as well as the marginals
of individual histories. One factorization works for all input vectors.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows
open Matrix FirstCorner FirstDecision FiniteMatrixQuantum

variable {I K J : Type} [Fintype I] [Fintype K]

def send (M : Matrix J (I × K) ℂ) (p : I → ℂ) : Matrix J K ℂ :=
  Matrix.of fun j k => ∑ i, M j (i,k) * p i

omit [Fintype K] in
theorem send_mul {L : Type} [Fintype L] (U : Matrix J L ℂ)
    (M : Matrix L (I × K) ℂ) (p : I → ℂ) :
    send (U * M) p = U * send M p := by
  ext
  simp only [send,of_apply,mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

structure Private (A B : FirstSlice.Write I K) : Prop where
  equal : ∀ h g, FirstSlice.retained A A h g = FirstSlice.retained B B h g
  erased : ∀ h g, FirstSlice.retained B A h g = 0
  isometry : ∀ p q : I → ℂ, (send A q * (send A p)ᴴ).trace = star p ⬝ᵥ q

theorem Private.plane {A B : FirstSlice.Write I K} (h : Private A B) :
    ∃ (U V : Write) (W : Matrix Bool (I × K) ℂ),
      Uᴴ*U = 1 ∧ Vᴴ*V = 1 ∧ Vᴴ*U = 0 ∧
      (∀ p, send A p = V * send W p) ∧ (∀ p, send B p = U * send W p) ∧
      ∀ p q : I → ℂ, (send W q * (send W p)ᴴ).trace = star p ⬝ᵥ q := by
  obtain ⟨he,hz⟩ := FirstSlice.gram h.equal h.erased
  obtain ⟨V,U,W,hv,hu,ho,ha,hb,_⟩ := FirstSlice.padded he hz
  have va (p : I → ℂ) : send A p = V * send W p := by rw [ha,send_mul]
  refine ⟨U,V,W,hu,hv,ho,va,fun p => by rw [hb,send_mul],?_⟩
  intro p q
  rw [← h.isometry,va,va,conjTranspose_mul,← Matrix.mul_assoc,
    trace_mul_comm _ Vᴴ,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul]

end Distinctions.Observer.FirstRows
