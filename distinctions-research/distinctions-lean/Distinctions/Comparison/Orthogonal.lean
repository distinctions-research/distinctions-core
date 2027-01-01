module

public import Distinctions.Comparison.TwoMoves
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# From orthogonal controls to a physical extension

*When Observers Compare*, §8, III implies I. Take the direct product of
the original group with the full orthogonal group. The graph embedding
keeps the original labels distinct even for a nonfaithful representation.
-/

noncomputable section
namespace Distinctions.Comparison
open scoped RealInnerProductSpace

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {v : V}

private theorem exists_mirror (hv : ‖v‖ = 1) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ x, R x = (2*⟪v,x⟫) • v - x := by
  let l := innerₛₗ ℝ v
  have hl : l v = 1 := by
    change ⟪v,v⟫ = 1
    rw [real_inner_self_eq_norm_sq,hv,one_pow]
  let R := LinearEquiv.ofInvolutive (reflection l v) (reflection_invol l v hl)
  have hiso (x : V) : ‖R x‖ = ‖x‖ := by
    have hsq : ‖R x‖^2 = ‖x‖^2 := by
      change ‖(2*⟪v,x⟫) • v - x‖^2 = ‖x‖^2
      rw [norm_sub_sq_real,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_left]
      ring
    nlinarith [norm_nonneg (R x),norm_nonneg x]
  exact ⟨⟨R,hiso⟩,fun _ => rfl⟩

/-- The coefficient of a real orthogonal representation always admits
a group extension with a single fixed restart pulse. -/
theorem orthogonal_extension (U : G →* (V ≃ₗᵢ[ℝ] V)) (hv : ‖v‖ = 1) :
    ∃ (φ : G →* G × (V ≃ₗᵢ[ℝ] V)) (F : G × (V ≃ₗᵢ[ℝ] V) → ℝ) (m : G × (V ≃ₗᵢ[ℝ] V)),
      Function.Injective φ ∧ (∀ x, F (φ x) = ⟪v,U x v⟫) ∧ Replacement F m := by
  obtain ⟨R,hR⟩ := exists_mirror hv
  let F (x : G × (V ≃ₗᵢ[ℝ] V)) := ⟪v,x.2 v⟫
  refine ⟨(MonoidHom.id G).prod U,F,(1,R),fun _ _ he => congrArg Prod.fst he,
    fun _ => rfl,?_,?_,?_⟩
  · intro x
    exact (abs_real_inner_le_norm v (x.2 v)).trans (by rw [x.2.norm_map,hv,one_mul])
  · change ⟪v,v⟫ = 1
    rw [real_inner_self_eq_norm_sq,hv,one_pow]
  · intro x y
    change (⟪v,x.2 (y.2 v)⟫ + ⟪v,x.2 (R (y.2 v))⟫)/2 =
      ⟪v,x.2 v⟫ * ⟪v,y.2 v⟫
    rw [hR,map_sub,map_smul,inner_sub_right,inner_smul_right]
    ring

theorem orthogonal_positive (U : G →* (V ≃ₗᵢ[ℝ] V)) (hv : ‖v‖ = 1)
    {ι : Type*} [Fintype ι] (g : ι → G) :
    (Matrix.of fun i j => ⟪v,U ((g i)⁻¹ * g j) v⟫).PosSemidef := by
  obtain ⟨φ,F,m,_,he,h⟩ := orthogonal_extension U hv
  exact extension_positive (f₀ := fun x => ⟪v,U x v⟫) φ he h g

end Distinctions.Comparison
