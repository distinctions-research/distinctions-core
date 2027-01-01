module

public import Distinctions.Memory.CriticalJet

@[expose] public section

/-!
# Scalar analytic critical values form a countable set

A countable stratification by derivative order and local charts of strictly
decreasing dimension suffice. The input set need not be a manifold, closed,
or even measurable. The value set may be infinite. The analytic hypothesis
is essential to the step from vanishing Taylor coefficients to local constancy.
-/

noncomputable section
namespace Distinctions.Memory.Critical
open Set Filter Topology
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {S : Set E}

omit [FiniteDimensional ℝ E] in
private theorem layers (hd : ∀ x ∈ S, fderiv ℝ f x = 0) :
    S ⊆ {x ∈ S | ∀ k : ℕ, iteratedFDeriv ℝ (k+1) f x = 0} ∪
      ⋃ k : ℕ, {x ∈ S | iteratedFDeriv ℝ (k+1) f x = 0 ∧
        iteratedFDeriv ℝ (k+1+1) f x ≠ 0} := by
  intro x hx
  by_cases h : ∀ k : ℕ, iteratedFDeriv ℝ (k+1) f x = 0
  · exact Or.inl ⟨hx,h⟩
  right
  by_contra h'
  apply h
  intro k
  induction k with
  | zero =>
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_one_apply, hd x hx, ContinuousLinearMap.zero_apply,
      ContinuousMultilinearMap.zero_apply]
  | succ k ih =>
    by_contra hn
    exact h' (mem_iUnion.mpr ⟨k,hx,ih,hn⟩)

private theorem countable_aux (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n → ∀ (f : E → ℝ) (S : Set E),
      (∀ x ∈ S, AnalyticAt ℝ f x) → (∀ x ∈ S, fderiv ℝ f x = 0) →
      (f '' S).Countable := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ hdim f S ha hd
    letI : ProperSpace E := FiniteDimensional.proper_real E
    refine Set.Countable.mono (image_mono (f:=f) (layers hd)) ?_
    rw [image_union, image_iUnion]
    refine Set.Countable.union ?_ (countable_iUnion fun k => ?_)
    · apply countable_of_local
      intro x hx
      refine ⟨{y | f y = f x},flat (ha x hx.1) hx.2, (countable_singleton (f x)).mono ?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact hy.2
    · apply countable_of_local
      intro x hx
      obtain ⟨g,hga,hgn,hgz⟩ := regular_equation (ha x hx.1) hx.2.2
      obtain ⟨W,φ,hW,hφ⟩ := chart hga hgn
      let T := {z : W | φ z ∈ S ∧ AnalyticAt ℝ φ z}
      have hl : Module.finrank ℝ W < n := hW.trans_eq hdim
      have hc : ((f ∘ φ) '' T).Countable := by
        apply ih _ hl W rfl
        · intro z hz
          exact (ha _ hz.1).comp hz.2
        · intro z hz
          rw [fderiv_comp z (ha _ hz.1).differentiableAt hz.2.differentiableAt,hd _ hz.1]
          rfl
      refine ⟨{y | g y = 0 → ∃ z, φ z = y ∧ AnalyticAt ℝ φ z}, hφ, hc.mono ?_⟩
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hza⟩ := hy.2 (hgz _ hy.1.2.1)
      exact ⟨z,⟨hz.symm ▸ hy.1.1,hza⟩,congrArg f hz⟩

/-- The scalar analytic form of the critical value argument. -/
theorem countable_image (ha : ∀ x ∈ S, AnalyticAt ℝ f x)
    (hd : ∀ x ∈ S, fderiv ℝ f x = 0) : (f '' S).Countable :=
  countable_aux _ E rfl f S ha hd

end Distinctions.Memory.Critical
