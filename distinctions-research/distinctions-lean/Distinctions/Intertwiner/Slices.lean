module

public import Distinctions.Intertwiner.Extract
public import Distinctions.Dimension.Bracket
public import Distinctions.Dimension.NoExtraPlane

@[expose] public section

/-!
# Why three directions, §5

Work on the entire span of the conjugate generators. Covariance may
be witnessed separately for each generator. The interface takes curves
of first-wire symmetries as input. It derives the intertwiner, its
infinitesimal identity and the inclusion needed for the bracket.
-/

noncomputable section
namespace Distinctions.Memory.Dimension
open Module
variable {E M I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup M] [Module ℝ M]

abbrev Slices (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] E

/-- A derivative is allowed if it is realized by a curve of symmetries
in the given family through identity. -/
def tangents (U : I → E ≃ₗᵢ[ℝ] E) : Set (E →ₗ[ℝ] E) :=
  {a | ∃ (c : ℝ → E →L[ℝ] E) (d : E →L[ℝ] E), d.toLinearMap = a ∧ c 0 = 1 ∧
    HasDerivAt c d 0 ∧ ∀ t, ∃ i, ∀ x, c t x = U i x}

/-- The two marginal dependences on the generator space. The kernel
implication must hold for linear combinations, not only for the chosen
generator or individual conjugates. -/
structure MarginalData (U : I → E ≃ₗᵢ[ℝ] E) (α β : M →ₗ[ℝ] Slices E) : Prop where
  transitive : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ i, U i x = y
  left : α ≠ 0
  skew : ∀ m y, Skew (α m y)
  reciprocal : ∀ m, β m = 0 → α m = 0
  transport : ∀ i m, ∃ k, (∀ x y, α k y (U i x) = U i (α m y x)) ∧ ∀ x, β k (U i x) = β m x
  generated : ∀ m y, α m y ∈ Submodule.span ℝ (tangents U)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ M]
  {U : I → E ≃ₗᵢ[ℝ] E} {α β : M →ₗ[ℝ] Slices E}

theorem MarginalData.intertwiner (h : MarginalData U α β) :
    ∃ j : Slices E, j ≠ 0 ∧ (∀ x, Skew (j x)) ∧ (∀ i x y, U i (j x y) = j (U i x) (U i y)) ∧
      (∀ a ∈ tangents U, slice_identity j a) ∧ ∀ x, j x ∈ Submodule.span ℝ (tangents U) := by
  obtain ⟨y,hy⟩ : ∃ y, (LinearMap.applyₗ (R:=ℝ) y).comp α ≠ 0 := by
    by_contra! hh
    exact h.left (LinearMap.ext fun m => LinearMap.ext fun y => LinearMap.congr_fun (hh y) m)
  let A : M →ₗ[ℝ] E →ₗ[ℝ] E := (LinearMap.applyₗ (R:=ℝ) y).comp α
  let V := fun (i : I) (a : E →ₗ[ℝ] E) =>
    (U i).toLinearEquiv.toLinearMap.comp (a.comp (U i).symm.toLinearEquiv.toLinearMap)
  have hcov : Intertwiner.Stable U V A β ⊤ := by
    intro i m _
    obtain ⟨k,hk,hb⟩ := h.transport i m
    refine ⟨k,Submodule.mem_top,?_,hb⟩
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (U i).surjective v
    change α k y (U i x) = U i (α m y ((U i).symm (U i x)))
    rw [LinearIsometryEquiv.symm_apply_apply,hk]
  obtain ⟨j,hj,he,hi⟩ := Intertwiner.extract U V A β h.transitive hy
    (fun m hm => LinearMap.congr_fun (h.reciprocal m hm) y) hcov
  have eq (i : I) (x z : E) : U i (j x z) = j (U i x) (U i z) := by
    rw [he]
    change U i (j x z) = U i (j x ((U i).symm (U i z)))
    rw [LinearIsometryEquiv.symm_apply_apply]
  refine ⟨j,hj,?_,eq,?_,?_⟩
  · intro x
    obtain ⟨m,hm⟩ := hi x
    rw [hm]; exact h.skew m y
  · rintro _ ⟨c,d,rfl,h₀,hd,hc⟩
    apply differentiate_slice c h₀ hd
    intro t x z
    obtain ⟨i,ht⟩ := hc t
    rw [ht,ht,ht,eq]
  · intro x
    obtain ⟨m,hm⟩ := hi x
    rw [hm]; exact h.generated m y

end Distinctions.Memory.Dimension
