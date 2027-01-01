module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# From first-wire equivariance to a Lie bracket

The only infinitesimal identities required are for a generating set of
first-wire motions. No assumption that their full span is a Lie algebra
is needed. All endomorphisms below act on the single response space.
-/

noncomputable section
namespace Distinctions.Memory.Dimension

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Infinitesimal equivariance for one operator, stated pointwise. -/
def slice_identity (j : E →ₗ[ℝ] E →ₗ[ℝ] E) (A : E →ₗ[ℝ] E) : Prop :=
  ∀ x y, j (A x) y = A (j x y) - j x (A y)

variable {j : E →ₗ[ℝ] E →ₗ[ℝ] E} {S : Set (E →ₗ[ℝ] E)}

/-- Differentiated equivariance extends by linearity, including differences
of first marginal slices at different ancillary preparations. -/
theorem slice_identity_span (hs : ∀ A ∈ S, slice_identity j A)
    {B : E →ₗ[ℝ] E} (hb : B ∈ Submodule.span ℝ S) : slice_identity j B := by
  induction hb using Submodule.span_induction with
  | mem a ha => exact hs a ha
  | zero => intro x y; simp
  | add a b _ _ ha hb =>
    intro x y
    simp only [LinearMap.add_apply, map_add, ha x y, hb x y]
    module
  | smul c a _ ha =>
    intro x y
    simp only [LinearMap.smul_apply, map_smul, ha x y, smul_sub]

/-- The bracket is `[x,y] = j x y`. Its image closes under commutators. -/
theorem bracket_commutator (hs : ∀ A ∈ S, slice_identity j A)
    (hj : ∀ x, j x ∈ Submodule.span ℝ S) (x y : E) :
    j (j x y) = (j x).comp (j y) - (j y).comp (j x) := by
  exact LinearMap.ext (slice_identity_span hs (hj x) y)

/-- Faithfulness makes the resulting bracket alternating. -/
theorem bracket_alternating (hs : ∀ A ∈ S, slice_identity j A)
    (hj : ∀ x, j x ∈ Submodule.span ℝ S) (hi : Function.Injective j) (x : E) :
    j x x = 0 := by
  apply hi
  rw [bracket_commutator hs hj, sub_self, map_zero]

theorem bracket_swap (hs : ∀ A ∈ S, slice_identity j A)
    (hj : ∀ x, j x ∈ Submodule.span ℝ S) (hi : Function.Injective j) (x y : E) :
    j x y = -j y x := by
  apply hi
  rw [map_neg, bracket_commutator hs hj, bracket_commutator hs hj, neg_sub]

/-- Jacobi in cyclic form. -/
theorem bracket_jacobi (hs : ∀ A ∈ S, slice_identity j A)
    (hj : ∀ x, j x ∈ Submodule.span ℝ S) (hi : Function.Injective j) (x y z : E) :
    j x (j y z) + j y (j z x) + j z (j x y) = 0 := by
  rw [bracket_swap hs hj hi z (j x y), slice_identity_span hs (hj x) y z,
    bracket_swap hs hj hi z x, map_neg]
  module

section Analytic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {k : W →ₗ[ℝ] W →ₗ[ℝ] W}

/-- The derivative of the finite equivariance relation along a single
first-wire motion gives the required slice identity. -/
theorem differentiate_slice [FiniteDimensional ℝ W]
    (F : ℝ → W →L[ℝ] W) {A : W →L[ℝ] W}
    (h₀ : F 0 = 1) (hd : HasDerivAt F A 0)
    (he : ∀ t x y, F t (k x y) = k (F t x) (F t y)) :
    slice_identity k A.toLinearMap := by
  intro x y
  let L : W →ₗ[ℝ] W →L[ℝ] W := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ k
  let K := L.toContinuousLinearMap
  have h (u : W) : HasDerivAt (fun t => F t u) (A u) 0 := by
    simpa using hd.clm_apply (hasDerivAt_const (0 : ℝ) u)
  have hd₁ := h (k x y)
  have hd₂ := (K.hasFDerivAt.comp_hasDerivAt 0 (h x)).clm_apply (h y)
  have heq : (fun t => F t (k x y)) = (fun t => K (F t x) (F t y)) :=
    funext (fun t => he t x y)
  rw [heq] at hd₁
  have he' := hd₁.unique hd₂
  simp only [Function.comp_apply, h₀] at he'
  change A (k x y) = k (A x) y + k x (A y) at he'
  exact eq_sub_iff_add_eq.mpr he'.symm

/-- Transitivity by equivariant changes of coordinates makes every nonzero
intertwiner faithful. -/
theorem injective_of_transitive (hne : k ≠ 0)
    (ht : ∀ x y : W, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ U : W ≃ₗ[ℝ] W, U x = y ∧ ∀ a b, U (k a b) = k (U a) (U b)) :
    Function.Injective k := by
  have hn {x : W} (hx : x ≠ 0) : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  intro a b hab
  by_contra hne'
  have hx := sub_ne_zero.mpr hne'
  apply hne
  apply LinearMap.ext
  intro y
  by_cases hy : y = 0
  · subst y; simp
  obtain ⟨U,hU,he⟩ := ht _ _ (hn hx) (hn hy)
  have hz : k ((‖y‖⁻¹ : ℝ) • y) = 0 := by
    rw [← hU]
    apply LinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := U.surjective z
    rw [← he, map_smul, map_sub, hab, sub_self, smul_zero, LinearMap.zero_apply,
      map_zero, LinearMap.zero_apply]
  rw [map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hy))

end Analytic
end Distinctions.Memory.Dimension
