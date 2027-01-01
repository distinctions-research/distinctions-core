module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-!
# Dimension reduction for analytic critical values

Near a regular zero of g, straighten the zero level set by the map
y ↦ y + (g y - L y) • v, where L is the derivative at the base point
and L v = 1. Its derivative is the identity. The analytic inverse on the
kernel of L gives a lower-dimensional parametrization of every nearby zero.
-/

noncomputable section
namespace Distinctions.Memory.Critical
open Set Filter Topology

/-- A local countability criterion that works on arbitrary subsets. -/
theorem countable_of_local {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {s : Set X} {f : X → Y}
    (h : ∀ x ∈ s, ∃ u ∈ 𝓝 x, (f '' (s ∩ u)).Countable) :
    (f '' s).Countable := by
  classical
  choose! u hu hc using h
  obtain ⟨t, hts, ht, hs⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := s) (f := u) (fun x hx => mem_nhdsWithin_of_mem_nhds (hu x hx))
  refine (ht.biUnion (t := fun x _ => f '' (s ∩ u x)) (fun x hx => hc x (hts hx))).mono ?_
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hxt,hxu⟩ := mem_iUnion₂.mp (hs hy)
  exact mem_iUnion₂.mpr ⟨x,hxt,y,⟨hy,hxu⟩,rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart {g : E → ℝ} {x : E} (ha : AnalyticAt ℝ g x)
    (hn : fderiv ℝ g x ≠ 0) :
    ∃ (W : Submodule ℝ E) (φ : W → E), Module.finrank ℝ W < Module.finrank ℝ E ∧
      ∀ᶠ y in 𝓝 x, g y = 0 → ∃ z, φ z = y ∧ AnalyticAt ℝ φ z := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := fderiv ℝ g x
  obtain ⟨v, hv⟩ : ∃ v, L v = 1 := by
    obtain ⟨a, ha⟩ : ∃ a, L a ≠ 0 := by
      by_contra! h
      exact hn (ContinuousLinearMap.ext h)
    exact ⟨(L a)⁻¹ • a, by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ha]⟩
  let W := LinearMap.ker L.toLinearMap
  have hW : W ≠ ⊤ := by
    intro h
    have he : L v = 0 := show v ∈ W by rw [h]; exact Submodule.mem_top
    exact one_ne_zero (hv.symm.trans he)
  let F := fun y => y + (g y - L y) • v
  have hF : AnalyticAt ℝ F x :=
    analyticAt_id.add ((ha.sub (L.analyticAt x)).smul (analyticAt_const (v:=v)))
  let I := ContinuousLinearEquiv.refl ℝ E
  have hd : fderiv ℝ F x = (I : E →L[ℝ] E) := by
    have h₁ := (hasFDerivAt_id (𝕜:=ℝ) x).add
      ((ha.hasStrictFDerivAt.hasFDerivAt.sub L.hasFDerivAt).smul_const v)
    refine h₁.fderiv.trans ?_
    ext a
    simp [L,I]
  have hs : HasStrictFDerivAt F (I : E →L[ℝ] E) x := hd ▸ hF.hasStrictFDerivAt
  let G := hs.localInverse F I x
  have hg : AnalyticAt ℝ G (F x) :=
    (hs.toPartialHomeomorph F).analyticAt_symm' hs.mem_toPartialHomeomorph_source hF hd
  refine ⟨W,G ∘ W.subtypeL,Submodule.finrank_lt hW,?_⟩
  filter_upwards [hs.eventually_left_inverse, hF.continuousAt.eventually hg.eventually_analyticAt]
    with y hy hy'
  intro hz
  have hmem : F y ∈ W := by
    change L (y + (g y - L y) • v) = 0
    simp [hz,hv]
  exact ⟨⟨F y,hmem⟩,hy,hy'.comp (f := W.subtypeL) (x := ⟨F y,hmem⟩) (W.subtypeL.analyticAt _)⟩

end Distinctions.Memory.Critical
