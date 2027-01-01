module

public import Distinctions.TwoDeletions.Exact
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Two deletions, p. 2. From hulls after erasures to the directional definition

All labels are retained until a deletion is made. In particular equal points
may appear at several labels. The point to be certified is the origin.
A nearest point argument handles arbitrary finite configurations, including
those with empty interior.
-/

noncomputable section
namespace Distinctions.TwoDeletions
open Finset
open scoped RealInnerProductSpace

variable {I V : Type} [Fintype I]

abbrev Space (I : Type) := EuclideanSpace ℝ I

private def coords (I : Type) : Space I ≃ₗ[ℝ] (I → ℝ) :=
  WithLp.linearEquiv 2 ℝ (I → ℝ)

def evaluation (x : Space I) : Point I :=
  (innerₛₗ ℝ x).comp (coords I).symm.toLinearMap

private theorem eval_at (x u : Space I) :
    evaluation x (coords I u) = ⟪x,u⟫ := by
  change ⟪x,(coords I).symm (coords I u)⟫ = _
  rw [LinearEquiv.symm_apply_apply]

theorem evaluation_surjective : Function.Surjective (evaluation (I := I)) := by
  intro f
  let g : NormedSpace.Dual ℝ (Space I) :=
    LinearMap.toContinuousLinearMap (f.comp (coords I).toLinearMap)
  refine ⟨(InnerProductSpace.toDual ℝ (Space I)).symm g, ?_⟩
  ext u
  obtain ⟨x,rfl⟩ := (coords I).surjective u
  rw [eval_at, InnerProductSpace.toDual_symm_apply]
  rfl

theorem zero_in_hull_iff (X : V → Space I) (s : Finset V) :
    0 ∈ convexHull ℝ (X '' (s : Set V)) ↔
      ∀ u, ∃ i ∈ s, 0 ≤ evaluation (X i) u := by
  let K := convexHull ℝ (X '' (s : Set V))
  have hin : ∀ i ∈ s, X i ∈ K := fun i hi => subset_convexHull ℝ _ ⟨i,hi,rfl⟩
  constructor
  · intro h u
    obtain ⟨u,rfl⟩ := (coords I).surjective u
    apply Classical.byContradiction
    intro hn
    have hs : X '' (s : Set V) ⊆ {x : Space I | ⟪u,x⟫ < 0} := by
      rintro _ ⟨i,hi,rfl⟩
      change ⟪u,X i⟫ < 0
      rw [real_inner_comm, ← eval_at]
      exact lt_of_not_ge (fun h' => hn ⟨i,hi,h'⟩)
    have hc : Convex ℝ {x : Space I | ⟪u,x⟫ < 0} :=
      convex_halfSpace_lt (innerₛₗ ℝ u).isLinear 0
    have hf : ⟪u,(0 : Space I)⟫ < 0 := convexHull_min hs hc h
    simp at hf
  · intro h
    obtain ⟨i,hi,_⟩ := h 0
    have hcomp : IsCompact K := (s.finite_toSet.image X).isCompact_convexHull
    have hc : Convex ℝ K := convex_convexHull _ _
    obtain ⟨v,hv,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
      ⟨X i,hin i hi⟩ hcomp.isComplete hc 0
    by_cases he : v = 0
    · exact he ▸ hv
    obtain ⟨j,hj,hpos⟩ := h (coords I (-v))
    have hp := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hmin _ (hin j hj)
    rw [zero_sub,inner_neg_left,inner_sub_right] at hp
    rw [eval_at,inner_neg_right,real_inner_comm] at hpos
    linarith [real_inner_self_pos.mpr he]

variable [DecidableEq V]

/-- Membership in every hull after at most t deletions from the labels s. -/
def Core (X : V → Space I) (t : ℕ) (s : Finset V) : Prop :=
  ∀ d ⊆ s, d.card ≤ t → 0 ∈ convexHull ℝ (X '' (↑(s \ d) : Set V))

variable [Fintype V]

theorem core_iff (X : V → Space I) (t : ℕ) (s : Finset V) :
    Core X t s ↔ ∀ u, t+1 ≤ (hits (evaluation ∘ X) u ∩ s).card := by
  constructor
  · intro h u
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro hcard
    obtain ⟨i,hi,hx⟩ := (zero_in_hull_iff X _).mp (h _ inter_subset_right hcard) u
    exact (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨mem_hits.mpr hx,(mem_sdiff.mp hi).1⟩)
  · intro h d _ hd
    apply (zero_in_hull_iff X _).mpr
    intro u
    obtain ⟨i,hi,hid⟩ := exists_mem_not_mem_of_card_lt_card
      (show d.card < (hits (evaluation ∘ X) u ∩ s).card from
        lt_of_le_of_lt hd (h u))
    exact ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp hi).2,hid⟩, (mem_hits (X := evaluation ∘ X)).mp (mem_inter.mp hi).1⟩

/-- Inclusion-minimality is stated for every proper sublist. -/
def MinimalHull (X : V → Space I) (t : ℕ) : Prop :=
  Core X t univ ∧ ∀ s ⊂ (univ : Finset V), ¬Core X t s

theorem minimal_hull_iff (X : V → Space I) (t : ℕ) :
    MinimalHull X t ↔ Minimal (evaluation ∘ X) (t+1) := by
  rw [minimal_iff]
  constructor
  · rintro ⟨hc,hm⟩
    refine ⟨by simpa only [core_iff,inter_univ] using hc, ?_⟩
    intro i
    apply Classical.byContradiction
    intro h
    apply hm (univ.erase i) (erase_ssubset (mem_univ _))
    rw [core_iff]
    intro u
    rw [inter_erase, inter_univ]
    exact le_of_not_gt (fun hlt => h ⟨u,hlt⟩)
  · rintro ⟨hc,hm⟩
    refine ⟨by simpa only [core_iff,inter_univ] using hc, ?_⟩
    intro s hs h
    obtain ⟨i,_,hi⟩ := exists_of_ssubset hs
    obtain ⟨u,hu⟩ := hm i
    apply not_le_of_gt hu
    refine ((core_iff X t s).mp h u).trans (card_le_card ?_)
    intro j hj
    have hh := mem_inter.mp hj
    exact mem_erase.mpr ⟨fun he => hi (he ▸ hh.2), hh.1⟩

/-- Possible sizes in the original geometric problem after translating the
point of interest to the origin. -/
def hullSizes (d t : ℕ) : Set ℕ :=
  {n | ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (_ : DecidableEq V)
    (X : V → Space I), Fintype.card I = d ∧ Fintype.card V = n ∧ MinimalHull X t}

theorem hullSizes_eq (d t : ℕ) : hullSizes d t = coreSizes d t := by
  classical
  ext n
  constructor
  · rintro ⟨I,V,fi,fv,dv,X,hd,hn,h⟩
    exact ⟨I,V,fi,fv,evaluation ∘ X,hd,hn,(minimal_hull_iff X t).mp h⟩
  · rintro ⟨I,V,fi,fv,F,hd,hn,h⟩
    choose X hX using fun i => evaluation_surjective (F i)
    refine ⟨I,V,fi,fv,inferInstance,X,hd,hn,(minimal_hull_iff X t).mpr ?_⟩
    rwa [show evaluation ∘ X = F from funext hX]

theorem hull_exact_two {d : ℕ} (hd : 1 ≤ d) (bai : 2 ≤ d → VmaxThree d) :
    IsGreatest (hullSizes d 2)
      (max (3*(d+1)) (optimum d + (d+2-optimum d) * (optimum d).choose 2)) := by
  rw [hullSizes_eq]
  exact exact_two hd bai

theorem hull_tetrahedron (t : ℕ) : 4*(t+1) ∈ hullSizes 3 t := by
  rw [hullSizes_eq]
  exact tetrahedron t

/-! ## Certificate interpretation -/

private theorem restricted_card (X : V → Space I) (s : Finset V) (u : I → ℝ) :
    (hits (fun i : s => evaluation (X i.val)) u).card =
      (hits (evaluation ∘ X) u ∩ s).card := by
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro i hi
    exact mem_inter.mpr ⟨mem_hits.mpr ((mem_hits (X := fun i : s =>
      evaluation (X i.val))).mp hi),i.property⟩
  · intro i hi
    obtain ⟨hh,hs⟩ := mem_inter.mp hi
    exact ⟨⟨i,hs⟩,mem_hits.mpr ((mem_hits (X := evaluation ∘ X)).mp hh),rfl⟩

/-- A minimal sublist can be relabelled by its surviving labels, with
no loss of multiplicity. -/
theorem prune {X : V → Space I} {t : ℕ} (h : Core X t univ) :
    ∃ s, Core X t s ∧ s.card ∈ coreSizes (Fintype.card I) t := by
  classical
  obtain ⟨s,hs,hmin⟩ := exists_min_image (univ.powerset.filter (Core X t)) card
    ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  have hc := (mem_filter.mp hs).2
  have hdir := (core_iff X t s).mp hc
  refine ⟨s,hc,I,↥s,inferInstance,inferInstance,fun i => evaluation (X i.val),
    rfl,Fintype.card_coe s,?_,?_⟩
  · intro u
    rw [restricted_card]
    exact hdir u
  · intro i
    have hfail : ¬Core X t (s.erase i.val) := fun he =>
      not_le_of_gt (card_erase_lt_of_mem i.property) (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr (subset_univ _),he⟩))
    rw [core_iff,not_forall] at hfail
    obtain ⟨u,hu⟩ := hfail
    rw [inter_erase] at hu
    have hi : i.val ∈ hits (evaluation ∘ X) u ∩ s := by
      apply Classical.byContradiction
      intro hn
      rw [erase_eq_of_not_mem hn] at hu
      exact hu (hdir u)
    refine ⟨u, mem_hits.mpr ((mem_hits (X := evaluation ∘ X)).mp (mem_inter.mp hi).1), ?_⟩
    rw [restricted_card]
    rw [card_erase_of_mem hi] at hu
    have := hdir u
    omega

/-- Uniform subcertificate sizes in dimension d with t erasures. -/
def certificates (d t : ℕ) : Set ℕ :=
  {n | ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq V] (X : V → Space I),
    Fintype.card I = d → Core X t univ → ∃ s, s.card ≤ n ∧ Core X t s}

theorem hull_le_certificate {d t n m : ℕ} (h : n ∈ hullSizes d t) (hm : m ∈ certificates d t) :
    n ≤ m := by
  obtain ⟨I,V,fi,fv,dv,X,hd,hn,hc,hmin⟩ := h
  obtain ⟨s,hs,hcore⟩ := hm I V X hd hc
  have he : s = univ := by
    apply Classical.byContradiction
    intro hne
    exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hne⟩) hcore
  rwa [he,card_univ,hn] at hs

theorem least_certificate {d t n : ℕ} (h : IsGreatest (hullSizes d t) n) :
    IsLeast (certificates d t) n := by
  constructor
  · intro I V fi fv dv X hd hc
    obtain ⟨s,hs,hsize⟩ := prune hc
    rw [hd, ← hullSizes_eq] at hsize
    exact ⟨s,h.2 hsize,hs⟩
  · exact fun _ hm => hull_le_certificate h.1 hm

/-- The least uniform size of a two-erasure hull certificate. -/
theorem certificate_exact_two {d : ℕ} (hd : 1 ≤ d) (bai : 2 ≤ d → VmaxThree d) :
    IsLeast (certificates d 2)
      (max (3*(d+1)) (optimum d + (d+2-optimum d) * (optimum d).choose 2)) :=
  least_certificate (hull_exact_two hd bai)

/-- The repeated tetrahedron forces the same lower bound on every
uniform certificate, independently of all hypergraph inputs. -/
theorem certificate_tetrahedron {t n : ℕ} (h : n ∈ certificates 3 t) :
    4*(t+1) ≤ n :=
  hull_le_certificate (hull_tetrahedron t) h

end Distinctions.TwoDeletions
