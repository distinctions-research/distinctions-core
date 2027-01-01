module

public import Distinctions.Intertwiner.Generators
public import Distinctions.Dimension.Three

@[expose] public section

/-!
# The first-wire reduction

Derive transitivity from operational registration. For an allowed
generator it is enough to realize the slice at each physical partner.
Taking a linear span then covers every unnormalized direction.
-/
noncomputable section
namespace Distinctions.Memory
open Branch Dimension Module
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

namespace Derivation
variable (P : Registration D) (Q : BallChart K)

theorem wire_transitive (hw : P.FirstWire) (hd : 2 ≤ finrank ℝ K.Dir)
    (x y : K.Coords) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ g : Wire D, rot Q g x = y := by
  obtain ⟨g,hg⟩ := P.transitive_small P.motions hd ((Q.sphere x).mpr hx) ((Q.sphere y).mpr hy)
  obtain ⟨C,hC⟩ := hw g
  let L := P.motions.gate K P.attainable_channels.valid g
  refine ⟨⟨L,C.val,hC⟩,Q.injective ?_⟩
  exact (Q.equivariant L x).trans hg

omit [FiniteDimensional ℝ J] in
theorem generated_of_front (B : Op J)
    (hf : ∀ b ∈ K.K, front D Q B b ∈ tangents (rot Q (D:=D))) (y : K.Coords) :
    alpha D Q B y ∈ Submodule.span ℝ (tangents (rot Q (D:=D))) := by
  let L : V →ₗ[ℝ] K.Coords →ₗ[ℝ] K.Coords :=
    { toFun := front D Q B
      map_add' := by intros; apply LinearMap.ext; intro; simp [front]
      map_smul' := by intros; apply LinearMap.ext; intro; simp [front] }
  have h : ∀ b : V, L b ∈ Submodule.span ℝ (tangents (rot Q (D:=D))) := by
    intro b
    have hb : b ∈ Submodule.span ℝ K.K := by rw [K.spans]; trivial
    induction hb using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (hf z hz)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | smul r _ _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ r h₁
  exact h (axis Q y)

end Derivation

namespace Dimension

theorem MarginalData.three {E M I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ M]
    {U : I → E ≃ₗᵢ[ℝ] E} {α β : M →ₗ[ℝ] Slices E} (h : MarginalData U α β) :
    finrank ℝ E = 3 := by
  obtain ⟨j,hj,hsk,he,hs,hg⟩ := h.intertwiner
  apply dimension_three j hj hsk _ (tangents U) hs hg
  intro x y hx hy
  obtain ⟨i,hi⟩ := h.transitive x y hx hy
  exact ⟨U i,hi,he i⟩

end Dimension
end Distinctions.Memory
