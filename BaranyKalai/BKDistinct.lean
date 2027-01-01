module

public import Distinctions.TwoDeletions.Geometry

@[expose] public section
noncomputable section
open Finset
open scoped Pointwise RealInnerProductSpace
namespace Distinctions.TwoDeletions

/-- A target in the convex hull of the surviving points for every deletion
of at most two points. The ground set contains no repeated elements. -/
def survivesTwo {I : Type} [Fintype I] (S : Finset (EuclideanSpace ℝ I))
    (p : EuclideanSpace ℝ I) : Prop :=
  ∀ D ⊆ S, D.card ≤ 2 → p ∈ convexHull ℝ ((↑S : Set (EuclideanSpace ℝ I)) \ ↑D)

/-- Uniform certificate sizes for arbitrary finite sets and arbitrary targets. -/
def setCertificates (d : ℕ) : Set ℕ :=
  {m | ∀ (I : Type) [Fintype I], Fintype.card I = d →
    ∀ (S : Finset (EuclideanSpace ℝ I)) (p : EuclideanSpace ℝ I), survivesTwo S p →
      ∃ T ⊆ S, T.card ≤ m ∧ survivesTwo T p}

variable {I V : Type} [Fintype I]

omit [Fintype I] in
private theorem translate (s : Set (Space I)) (p : Space I) :
    p ∈ convexHull ℝ s ↔ 0 ∈ convexHull ℝ ((fun x => -p + x) '' s) := by
  change _ ↔ (0 : Space I) ∈ convexHull ℝ ((-p) +ᵥ s)
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem]
  simp

/-- An injective labelling commutes with every possible deletion. Translation
then turns the specified target into the origin. -/
private theorem relabel [DecidableEq V] (e : V ↪ Space I) (p : Space I) (s : Finset V) :
    survivesTwo (s.map e) p ↔ Core (fun i => -p + e i) 2 s := by
  classical
  have h (D : Finset V) :
      p ∈ convexHull ℝ ((↑(s.map e) : Set (Space I)) \ ↑(D.map e)) ↔
      (0 : Space I) ∈ convexHull ℝ ((fun i => -p + e i) '' (↑(s \ D) : Set V)) := by
    rw [← coe_sdiff, ← map_sdiff, coe_map, translate, Set.image_image]
  constructor
  · intro hS D hD hk
    exact (h D).mp (hS (D.map e) (map_subset_map.mpr hD) (by simpa using hk))
  · intro hc D hD hk
    obtain ⟨d,hd,rfl⟩ := subset_map_iff.mp hD
    exact (h d).mpr (hc d hd (by simpa using hk))

theorem set_upper {d m : ℕ} (h : m ∈ certificates d 2) : m ∈ setCertificates d := by
  classical
  intro I fi hd S p hp
  let e : (↥S) ↪ Space I := Function.Embedding.subtype (· ∈ S)
  have he : univ.map e = S := by
    change S.attach.map _ = S
    exact attach_map_val
  have hc : Core (fun i => -p + e i) 2 univ := (relabel e p univ).mp (by rw [he]; exact hp)
  obtain ⟨s,hn,hs⟩ := h I (↥S) _ hd hc
  refine ⟨s.map e, ?_, by simpa using hn, (relabel e p s).mpr hs⟩
  exact (map_subset_map.mpr (subset_univ s)).trans (le_of_eq he)

variable [Fintype V]

/-- Positive radial rescaling leaves every directional hit unchanged.
Choose distinct radii to turn labels into distinct points. -/
private theorem distinct_realization (F : V → Point I) (h : Minimal F 3)
    (hne : ∀ i, F i ≠ 0) [DecidableEq V] :
    ∃ e : V ↪ Space I, MinimalHull (fun i => e i) 2 := by
  classical
  choose X hx using fun i => evaluation_surjective (F i)
  have hn (i : V) : 0 < ‖X i‖ := by
    apply norm_pos_iff.mpr
    intro hi
    apply hne i
    rw [← hx, hi]
    ext u
    simp [evaluation]
  let r (i : V) : ℝ := ((Fintype.equivFin V i).val : ℝ) + 1
  have hr (i : V) : 0 < r i := by unfold r; positivity
  let c (i : V) : ℝ := r i / ‖X i‖
  have hc (i : V) : 0 < c i := div_pos (hr i) (hn i)
  let Y (i : V) := c i • X i
  have hy (i : V) : ‖Y i‖ = r i := by
    rw [show Y i = c i • X i from rfl, norm_smul, Real.norm_of_nonneg (hc i).le]
    exact div_mul_cancel₀ _ (hn i).ne'
  have inj : Function.Injective Y := by
    intro i j he
    have he' := congrArg norm he
    rw [hy, hy] at he'
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    unfold r at he'
    exact_mod_cast add_right_cancel he'
  have same (u : I → ℝ) : hits (evaluation ∘ Y) u = hits F u := by
    ext i
    rw [mem_hits, mem_hits, Function.comp_apply, ← hx i]
    simp only [evaluation, Y, LinearMap.comp_apply, innerₛₗ_apply_apply, real_inner_smul_left,
      mul_nonneg_iff_of_pos_left (hc i)]
  refine ⟨⟨Y,inj⟩, (minimal_hull_iff Y 2).mpr ?_⟩
  simpa only [Minimal, same] using h

theorem set_lower {d m : ℕ} (hd : 1 ≤ d) (h : m ∈ setCertificates d) : bound d ≤ m := by
  classical
  obtain ⟨I,V,fi,fv,F,hi,hv,hmin,hn⟩ := nonzero_lower hd
  obtain ⟨e,hc,hm⟩ := distinct_realization F hmin hn
  have survive (s : Finset V) : survivesTwo (s.map e) 0 ↔ Core (fun i => e i) 2 s := by
    simpa using relabel e 0 s
  obtain ⟨s,hs,hsm,hsp⟩ := h I hi _ 0 ((survive univ).mpr hc)
  obtain ⟨t,ht,rfl⟩ := subset_map_iff.mp hs
  have eq : t = univ := by
    by_contra he
    exact hm t (Finset.ssubset_iff_subset_ne.mpr ⟨ht,he⟩) ((survive t).mp hsp)
  simpa [eq, hv] using hsm

end Distinctions.TwoDeletions
