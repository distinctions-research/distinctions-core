module

public import Distinctions.Comparison.Cyclic

@[expose] public section

/-!
# The orthogonal model and equivalence of Theorem 1

Left translation acts by isometries on the cyclic space. Keeping the
inner product space before completion suffices for the representation.
-/

noncomputable section
universe u
namespace Distinctions.Comparison
open scoped RealInnerProductSpace

variable {G : Type u} [Group G] {f : G → ℝ}

namespace Cyclic

def act (f : G → ℝ) (a : G) : space f →ₗ[ℝ] space f where
  toFun x := ⟨fun g => x.val (a⁻¹*g),by
    obtain ⟨x,hx⟩ := x
    change (fun g => x (a⁻¹*g)) ∈ space f
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      have he : (fun g => col f i (a⁻¹*g)) = col f (a*i) := by
        ext g
        simp [col,mul_assoc]
      rw [he]
      exact (v f _).property
    | zero => exact (space f).zero_mem
    | add x y _ _ hx hy => exact (space f).add_mem hx hy
    | smul r x _ hx => exact (space f).smul_mem r hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem act_v (f : G → ℝ) (a i : G) : act f a (v f i) = v f (a*i) := by
  apply Subtype.ext
  funext g
  change col f i (a⁻¹*g) = col f (a*i) g
  simp [col,mul_assoc]

theorem act_one (f : G → ℝ) (x : space f) : act f 1 x = x := by
  apply Subtype.ext
  funext g
  change x.val ((1:G)⁻¹*g) = _
  rw [inv_one,one_mul]

theorem act_mul (f : G → ℝ) (a b : G) (x : space f) :
    act f (a*b) x = act f a (act f b x) := by
  apply Subtype.ext
  funext g
  change x.val ((a*b)⁻¹*g) = x.val (b⁻¹*(a⁻¹*g))
  simp [mul_assoc]

def shift (f : G → ℝ) (a : G) : space f ≃ₗ[ℝ] space f where
  toLinearMap := act f a
  invFun := act f a⁻¹
  left_inv x := by change act f a⁻¹ (act f a x) = x; rw [← act_mul,inv_mul_cancel,act_one]
  right_inv x := by change act f a (act f a⁻¹ x) = x; rw [← act_mul,mul_inv_cancel,act_one]

theorem invariant (h : PositiveKernel f) (a : G) (x y : space f) :
    row h (act f a x) (act f a y) = row h x y := by
  obtain ⟨ι,_,g,c,rfl⟩ := expansion f y
  simp only [map_sum,map_smul,act_v,row_v]
  apply Finset.sum_congr rfl
  intro i _
  have he : eval f (a*g i) (act f a x) = eval f (g i) x := by
    change x.val (a⁻¹*(a*g i)) = x.val (g i)
    rw [inv_mul_cancel_left]
  rw [he]

end Cyclic

/-- Statement III, with no dimension assumption. -/
def OrthogonalModel (f : G → ℝ) : Prop :=
  ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (u : V) (U : G →* (V ≃ₗᵢ[ℝ] V)), ‖u‖ = 1 ∧ ∀ x, f x = ⟪u,U x u⟫

/-- Statement I, with the original controls kept by an injective map. -/
def Extends (f : G → ℝ) : Prop :=
  ∃ (H : Type u) (_ : Group H) (φ : G →* H) (F : H → ℝ) (m : H),
    Function.Injective φ ∧ (∀ x, F (φ x) = f x) ∧ Replacement F m

open Cyclic

theorem PositiveKernel.model (h : PositiveKernel f) (h₁ : f 1 = 1) : OrthogonalModel f := by
  letI : InnerProductSpace.Core ℝ (space f) := core h h₁
  letI : NormedAddCommGroup (space f) := @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ _
  letI : InnerProductSpace ℝ (space f) := InnerProductSpace.ofCore (core h h₁)
  have hs (a : G) (x : space f) : ‖shift f a x‖ = ‖x‖ := by
    have he : ‖shift f a x‖^2 = ‖x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      exact invariant h a x x
    nlinarith [norm_nonneg (shift f a x),norm_nonneg x]
  let U : G →* (space f ≃ₗᵢ[ℝ] space f) := {
    toFun a := ⟨shift f a,hs a⟩
    map_one' := LinearIsometryEquiv.ext (act_one f)
    map_mul' := fun a b => LinearIsometryEquiv.ext (act_mul f a b) }
  refine ⟨space f,inferInstance,inferInstance,v f 1,U,?_,?_⟩
  · have he : ‖v f 1‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change row h (v f 1) (v f 1) = 1
      rw [row_v]
      change f ((1:G)⁻¹*1) = 1
      simp [h₁]
    nlinarith [norm_nonneg (v f 1)]
  · intro x
    change f x = row h (v f 1) (act f x (v f 1))
    rw [act_v,mul_one,symmetric,row_v]
    change f x = f ((1:G)⁻¹*x)
    simp

theorem OrthogonalModel.extends_group (h : OrthogonalModel f) : Extends f := by
  obtain ⟨V,_,_,u,U,hu,hf⟩ := h
  obtain ⟨φ,F,m,hi,he,hR⟩ := orthogonal_extension U hu
  exact ⟨_,inferInstance,φ,F,m,hi,fun x => (he x).trans (hf x).symm,hR⟩

theorem Extends.positiveKernel (h : Extends f) : PositiveKernel f := by
  obtain ⟨H,_,φ,F,m,_,he,hR⟩ := h
  intro ι fi g
  have hk : kernel f g = kernel F (φ ∘ g) := by
    funext i j
    simp [kernel,← he]
  rw [hk]
  exact hR.positive _

/-- The three main conditions of Theorem 1 are equivalent. -/
theorem comparison_iff (h₁ : f 1 = 1) :
    (Extends f ↔ PositiveKernel f) ∧ (PositiveKernel f ↔ OrthogonalModel f) :=
  ⟨⟨Extends.positiveKernel,fun h => (h.model h₁).extends_group⟩,
    ⟨fun h => h.model h₁,fun h => h.extends_group.positiveKernel⟩⟩

end Distinctions.Comparison
