module

public import Distinctions.Observer.ServiceGatePacking

@[expose] public section

/-!
# Borrowing space for one unknown exchange

A launch stores the two values of a residual in orthogonal copies
of the legal space S. The entire store E then either travels unchanged
or undergoes J. A receiver sees just the returning order. The requested
output restores the original job, transformed by A if exchange took
place, in the prescribed embedding B. This includes a fixed helper state.
-/

noncomputable section
namespace Distinctions.Observer.Borrow

open Module
open scoped InnerProductSpace ComplexConjugate

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The four equations list both launch values and both possible
flights. The unitary used at the end depends only on their parity. -/
def Service (J : E ≃ₗᵢ[ℂ] E) (A : S ≃ₗᵢ[ℂ] S) (B : S →ₗᵢ[ℂ] E) : Prop :=
  ∃ (V W : S →ₗᵢ[ℂ] E) (R T : E ≃ₗᵢ[ℂ] E),
    (∀ x y, ⟪V x, W y⟫_ℂ = 0) ∧
    (∀ x, R (V x) = B x) ∧ (∀ x, T (W x) = B x) ∧
    (∀ x, T (J (V x)) = B (A x)) ∧ (∀ x, R (J (W x)) = B (A x))

/-- A pair of orthogonal writes is one isometry even when the bit
and the job are in a joint superposition. -/
theorem coherent (V W : S →ₗᵢ[ℂ] E) (ho : ∀ x y, ⟪V x, W y⟫_ℂ = 0) :
    ∃ L : (PiLp 2 fun _ : Bool => S) →ₗᵢ[ℂ] E, ∀ x, L x = V (x false) + W (x true) := by
  let f : (PiLp 2 fun _ : Bool => S) →ₗ[ℂ] E :=
    { toFun := fun x => V (x false) + W (x true)
      map_add' := by intro x y; simp; abel
      map_smul' := by intro a x; simp [smul_add] }
  have hh (x y) : ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ := by
    have h : ⟪W (x true), V (y false)⟫_ℂ = 0 := inner_eq_zero_symm.mpr (ho _ _)
    change ⟪V (x false) + W (x true), V (y false) + W (y true)⟫_ℂ = _
    rw [inner_add_left,inner_add_right,inner_add_right,ho,h,V.inner_map_map,W.inner_map_map,
      PiLp.inner_apply,Fintype.sum_bool]
    abel
  exact ⟨f.isometryOfInner hh,fun _ => rfl⟩

/-- Match two embeddings by a unitary on the full ambient space. -/
theorem complete [FiniteDimensional ℂ E] (V B : S →ₗᵢ[ℂ] E) :
    ∃ R : E ≃ₗᵢ[ℂ] E, ∀ x, R (V x) = B x := by
  let L := B.comp V.equivRange.symm.toLinearIsometry
  have hs : Function.Surjective L.extend :=
    LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective
  refine ⟨LinearIsometryEquiv.ofSurjective L.extend hs,fun x => ?_⟩
  change L.extend (V.equivRange x) = B x
  rw [L.extend_apply]
  change B (V.equivRange.symm (V.equivRange x)) = B x
  rw [V.equivRange.symm_apply_apply]

variable {J : E ≃ₗᵢ[ℂ] E} {A : S ≃ₗᵢ[ℂ] S} {B : S →ₗᵢ[ℂ] E}

/-- The common return tests force orthogonality to the exchanged
image. Conversely, the second write can be chosen by conjugation. -/
theorem orbit [FiniteDimensional ℂ E] (hj : Function.Involutive J)
    (ha : Function.Involutive A) :
    Service J A B ↔ ∃ V : S →ₗᵢ[ℂ] E, ∀ x y, ⟪V x, J (V y)⟫_ℂ = 0 := by
  constructor
  · rintro ⟨V,W,_,T,ho,_,hw,hv,_⟩
    refine ⟨V,fun x y => ?_⟩
    have eq : J (V y) = W (A y) := T.injective ((hv y).trans (hw (A y)).symm)
    rw [eq,ho]
  · rintro ⟨V,ho⟩
    let W := J.toLinearIsometry.comp (V.comp A.toLinearIsometry)
    obtain ⟨R,hr⟩ := complete V B
    obtain ⟨T,ht⟩ := complete W B
    refine ⟨V,W,R,T,fun x y => ho x (A y),hr,ht,?_,?_⟩
    · intro x
      have eq : W (A x) = J (V x) := by
        change J (V (A (A x))) = _
        rw [ha x]
      rw [← eq,ht]
    · intro x
      change R (J (J (V (A x)))) = _
      rw [hj _,hr]

end Distinctions.Observer.Borrow
