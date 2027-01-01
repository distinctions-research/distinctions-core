module

public import Distinctions.Observer.BorrowSector

@[expose] public section

/-!
# One conserved control, one receiver visit

A visits the store, C visits once and A returns. On each branch of
the conserved control the first material operation is L. The last is
the inverse of F. The middle unitary is common to both branches.
Undoing the last visit gives the equation in Visits. A single product
inner-product identity suffices for necessity, in any receiver space.
-/

noncomputable section
namespace Distinctions.Observer.AccessVisit
open Module Submodule
open scoped InnerProductSpace

variable {S E C P : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]

def ProductForm (pair : E → C → P) : Prop :=
  ∀ x y c d, ⟪pair x c, pair y d⟫_ℂ = ⟪x,y⟫_ℂ * ⟪c,d⟫_ℂ

def Visits (B : S →ₗᵢ[ℂ] E) (pair : E → C → P) : Prop :=
  ∃ (L F : Bool → E ≃ₗᵢ[ℂ] E) (U : Bool → C ≃ₗᵢ[ℂ] C) (V : P ≃ₗᵢ[ℂ] P),
    (¬ ∃ z : ℂ, ∀ d, U true d = z • U false d) ∧
    ∀ a x c, V (pair (L a (B x)) c) = pair (F a (B x)) (U a c)

theorem separate (U V : C ≃ₗᵢ[ℂ] C) (a b : ℂ)
    (hne : ¬ ∃ z : ℂ, ∀ d, V d = z • U d)
    (h : ∀ c d, a * ⟪c,d⟫_ℂ = b * ⟪U c,V d⟫_ℂ) : a = 0 := by
  by_cases hb : b = 0
  · by_contra ha
    apply hne
    refine ⟨0,fun d => ?_⟩
    have e := h d d
    rw [hb,zero_mul] at e
    rw [inner_self_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ha),map_zero,map_zero,smul_zero]
  apply False.elim
  apply hne
  refine ⟨a/b, fun d => ext_inner_left ℂ fun v => ?_⟩
  obtain ⟨c,rfl⟩ := U.surjective v
  rw [inner_smul_right,U.inner_map_map,div_mul_eq_mul_div,eq_div_iff hb,mul_comm,← h]

variable [FiniteDimensional ℂ E]

theorem necessary {B : S →ₗᵢ[ℂ] E} {pair : E → C → P}
    (hp : ProductForm pair) (h : Visits B pair) : 2 * finrank ℂ S ≤ finrank ℂ E := by
  obtain ⟨L,F,U,V,hne,hv⟩ := h
  let f := ((L false).toLinearIsometry.comp B).toLinearMap
  let g := ((L true).toLinearIsometry.comp B).toLinearMap
  have he (x y : S) : ⟪f x,g y⟫_ℂ = 0 := by
    apply separate (U false) (U true) _ ⟪F false (B x),F true (B y)⟫_ℂ hne
    intro c d
    have a := V.inner_map_map (pair (L false (B x)) c) (pair (L true (B y)) d)
    rw [hv,hv,hp,hp] at a
    exact a.symm
  have hm (y : S) : g y ∈ (LinearMap.range f)ᗮ := by
    apply (mem_orthogonal _ _).mpr
    rintro _ ⟨x,rfl⟩
    exact he x y
  have hi : Function.Injective g := (L true).injective.comp B.injective
  have hl := LinearMap.finrank_le_finrank_of_injective (f := g.codRestrict _ hm)
    (fun _ _ e => hi (congrArg Subtype.val e))
  have ht := (LinearMap.range f).finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj (show Function.Injective f from
    (L false).injective.comp B.injective)] at ht
  omega

end Distinctions.Observer.AccessVisit
