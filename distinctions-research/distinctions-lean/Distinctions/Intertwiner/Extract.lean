module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Extracting a single copy of a sphere-transitive representation

A nonzero signal A depends linearly on the observation B. The latter
is an H-valued linear function of the direction. On a minimal stable
subspace still seen by A, just one scalar component of B suffices.
Its Riesz vector ranges over all directions. This avoids assuming
an invariant splitting of the generator space.
-/

noncomputable section
namespace Distinctions.Intertwiner
open Module
open scoped RealInnerProductSpace

variable {E M H F I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup H] [Module ℝ H]
  [AddCommGroup F] [Module ℝ F]

/-- The conjugated witness can be chosen separately at each point. -/
def Stable (U : I → E ≃ₗᵢ[ℝ] E) (V : I → F → F)
    (A : M →ₗ[ℝ] F) (B : M →ₗ[ℝ] E →ₗ[ℝ] H) (N : Submodule ℝ M) :=
  ∀ i m, m ∈ N → ∃ n ∈ N, A n = V i (A m) ∧ ∀ x, B n (U i x) = B m x

variable (U : I → E ≃ₗᵢ[ℝ] E) (V : I → F → F)
  (A : M →ₗ[ℝ] F) (B : M →ₗ[ℝ] E →ₗ[ℝ] H)

theorem span_of_transitive (ht : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ i, U i x = y)
    (P : Submodule ℝ E) (hi : ∀ i x, x ∈ P → U i x ∈ P)
    {x : E} (hx : x ∈ P) (hne : x ≠ 0) : P = ⊤ := by
  have normed (z : E) (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  refine top_unique fun y _ => ?_
  by_cases hy : y = 0
  · rw [hy]; exact P.zero_mem
  obtain ⟨i,h⟩ := ht _ _ (normed _ hne) (normed _ hy)
  have hm := hi i _ (P.smul_mem ‖x‖⁻¹ hx)
  rw [h] at hm
  simpa only [smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)] using P.smul_mem ‖y‖ hm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] [FiniteDimensional ℝ M]

/- Choose a scalar projection which detects the prescribed observation. -/
omit [FiniteDimensional ℝ M] in
theorem component {m : M} (hb : B m ≠ 0) :
    ∃ p : M →ₗ[ℝ] E, p m ≠ 0 ∧ ∀ n k (g : E ≃ₗᵢ[ℝ] E),
      (∀ x, B n (g x) = B k x) → p n = g (p k) := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨x,hx⟩ : ∃ x, B m x ≠ 0 := by
    by_contra! h; exact hb (LinearMap.ext h)
  let b := finBasis ℝ H
  obtain ⟨i,hi⟩ : ∃ i, b.coord i (B m x) ≠ 0 := by
    by_contra! h
    exact hx (b.repr.injective (by rw [map_zero]; exact Finsupp.ext h))
  let L : M →ₗ[ℝ] E →ₗ[ℝ] ℝ := {
    toFun := fun v => (b.coord i).comp (B v)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  let p := (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ L
  have hp (n : M) (z : E) : ⟪p n,z⟫ = b.coord i (B n z) :=
    InnerProductSpace.toDual_symm_apply
  refine ⟨p,fun h => hi (by rw [← hp,h,inner_zero_left]),?_⟩
  intro n k g h
  apply ext_inner_right ℝ
  intro v
  obtain ⟨z,rfl⟩ := g.surjective v
  rw [g.inner_map_map,hp,hp,h]

/-- If B determines A and the transformation laws agree, a single
copy of E already gives a nonzero equivariant map into the image of A.
No action law, inverse lifts or metric on M is needed. -/
theorem extract (ht : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ i, U i x = y)
    (hn : A ≠ 0) (hk : ∀ m, B m = 0 → A m = 0) (h : Stable U V A B ⊤) :
    ∃ j : E →ₗ[ℝ] F, j ≠ 0 ∧ (∀ i x, j (U i x) = V i (j x)) ∧
      ∀ x, ∃ m, j x = A m := by
  classical
  let Good (N : Submodule ℝ M) := Stable U V A B N ∧ ∃ m ∈ N, A m ≠ 0
  have ex : ∃ d, ∃ N : Submodule ℝ M, Good N ∧ finrank ℝ N = d := by
    refine ⟨_,⊤,⟨h,?_⟩,rfl⟩
    by_contra! ha
    exact hn (LinearMap.ext fun m => ha m Submodule.mem_top)
  obtain ⟨N,⟨hs,m,hm,hma⟩,hd⟩ := Nat.find_spec ex
  obtain ⟨p,hp,hcov⟩ := component B (m:=m) (fun h' => hma (hk m h'))
  have small : ∀ k ∈ N, p k = 0 → A k = 0 := by
    intro k hk' hpk
    by_contra hne
    let T := N ⊓ LinearMap.ker p
    have hT : Good T := by
      refine ⟨?_,k,⟨hk',hpk⟩,hne⟩
      intro i a ha
      obtain ⟨b,hb,hf,hg⟩ := hs i a ha.1
      exact ⟨b,⟨hb,LinearMap.mem_ker.mpr (by
        rw [hcov b a (U i) hg,LinearMap.mem_ker.mp ha.2,map_zero])⟩,hf,hg⟩
    have hlt : T < N := lt_of_le_of_ne inf_le_left fun heq =>
      hp (LinearMap.mem_ker.mp (show m ∈ T from heq.symm ▸ hm).2)
    have hmin : Nat.find ex ≤ finrank ℝ T := Nat.find_min' ex ⟨T,hT,rfl⟩
    exact not_le_of_gt (Submodule.finrank_lt_finrank_of_lt hlt) (hd.trans_le hmin)
  have htop : LinearMap.range (p.domRestrict N) = ⊤ := by
    refine span_of_transitive U ht _ ?_ ⟨⟨m,hm⟩,rfl⟩ hp
    rintro i _ ⟨⟨a,ha⟩,rfl⟩
    obtain ⟨b,hb,_,hg⟩ := hs i a ha
    exact ⟨⟨b,hb⟩,hcov b a (U i) hg⟩
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective _ htop
  let j := (A.domRestrict N).comp r
  have hj (k : M) (hk' : k ∈ N) : j (p k) = A k := by
    apply sub_eq_zero.mp
    change A (r (p k)) - A k = 0
    rw [← map_sub]
    apply small _ (N.sub_mem (r _).property hk')
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hr _)
  refine ⟨j,fun hz => hma (by rw [← hj m hm,hz]; rfl),?_,fun x => ⟨r x,rfl⟩⟩
  intro i x
  obtain ⟨k,hk',ha,hb⟩ := hs i (r x) (r x).property
  have he : p (r x) = x := LinearMap.congr_fun hr x
  have he' := hcov k (r x) (U i) hb
  rw [he] at he'
  rw [← he',hj k hk',ha]
  rfl

end Distinctions.Intertwiner
