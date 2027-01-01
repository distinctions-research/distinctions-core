module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! # A countable continuous observable on the punctured space -/
noncomputable section
namespace Distinctions.Memory
open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem join_away {x y : E} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}) :
    JoinedIn ({0}ᶜ : Set E) x y := by
  apply JoinedIn.of_segment_subset
  rintro z ⟨a,b,ha,hb,hab,rfl⟩ hz
  change a • x + b • y = 0 at hz
  rcases eq_or_ne b 0 with he|he
  · rw [he,add_zero] at hab
    rw [he,hab,zero_smul,one_smul,add_zero] at hz
    exact hx hz
  apply hy
  have h : b • y ∈ Submodule.span ℝ {x} := by
    rw [eq_neg_of_add_eq_zero_right hz]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _)))
  simpa only [inv_smul_smul₀ he] using (Submodule.span ℝ {x}).smul_mem b⁻¹ h

theorem punctured_connected (hd : 2 ≤ Module.finrank ℝ E) :
    IsPathConnected ({0}ᶜ : Set E) := by
  haveI := Module.nontrivial_of_finrank_pos (R:=ℝ) (M:=E) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  refine ⟨x,hx,?_⟩
  intro y hy
  by_cases he : y ∈ Submodule.span ℝ {x}
  · have hne : Submodule.span ℝ {x} ≠ ⊤ := by
      intro h
      have hi := finrank_span_singleton (K:=ℝ) hx
      rw [h,finrank_top] at hi
      omega
    have hw : ∃ w, w ∉ Submodule.span ℝ {x} := by
      by_contra! h
      exact hne (top_unique fun w _ => h w)
    obtain ⟨w,hw⟩ := hw
    have hwy : w ∉ Submodule.span ℝ {y} := fun h =>
      hw (((Submodule.span_singleton_le_iff_mem _ _).mpr he) h)
    exact (join_away hx hw).trans (join_away hy hwy).symm
  exact join_away hx he

omit [NormedSpace ℝ E] in
theorem countable_constant {s : Set E} (hs : IsPreconnected s) {f : E → ℝ}
    (hf : ContinuousOn f s) (hc : (f '' s).Countable) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have bound {a b} (ha : a ∈ s) (hb : b ∈ s) : f b ≤ f a := by
    have h := (hc.mono (hs.intermediate_value ha hb hf)).measure_zero volume
    rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at h
    exact sub_nonpos.mp h
  exact le_antisymm (bound hy hx) (bound hx hy)

end Distinctions.Memory
