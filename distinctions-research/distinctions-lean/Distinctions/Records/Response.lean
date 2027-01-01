module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
# Compression, eraser response and visible hidden directions

The sets of past and future operators may differ. Neither needs to be finite.
The projection π and the section i are linear maps of spans. No physical
operation implementing i ∘ π is assumed. The eraser result explicitly states
the extra identity required of the two physical comparisons.
-/

noncomputable section
namespace Distinctions.Response
open Module

variable {𝕜 P J : Type*} [Field 𝕜]
  [AddCommGroup P] [Module 𝕜 P] [AddCommGroup J] [Module 𝕜 J]
  (π : J →ₗ[𝕜] P) (i : P →ₗ[𝕜] J)

/-- Compression to the visible space. -/
def compress (u : End 𝕜 J) : End 𝕜 P := π.comp (u.comp i)

/-- The residual after reconstructing the visible coordinates. -/
def hidden : End 𝕜 J := LinearMap.id - i.comp π

/-- Difference between compressing a composite and composing its compressions. -/
def defect (u v : End 𝕜 J) : End 𝕜 P :=
  compress π i (u * v) - compress π i u * compress π i v

theorem hidden_ker (h : π.comp i = LinearMap.id) (x : J) :
    hidden π i x ∈ LinearMap.ker π := by
  have hx : π (i (π x)) = π x := LinearMap.congr_fun h (π x)
  change π (x - i (π x)) = 0
  rw [map_sub, hx, sub_self]

theorem hidden_idempotent (h : π.comp i = LinearMap.id) :
    hidden π i * hidden π i = hidden π i := by
  apply LinearMap.ext
  intro x
  have hx := LinearMap.mem_ker.mp (hidden_ker π i h x)
  change hidden π i x - i (π (hidden π i x)) = hidden π i x
  rw [hx, map_zero, sub_zero]

/-- This factorization is algebraic even before assuming π ∘ i = id. -/
theorem defect_split (u v : End 𝕜 J) :
    defect π i u v = compress π i (u * hidden π i * v) := by
  apply LinearMap.ext
  intro p
  change π (u (v (i p))) - π (u (i (π (v (i p))))) =
    π (u (v (i p) - i (π (v (i p)))))
  rw [map_sub, map_sub]

theorem eraser_echo (E D₀ : End 𝕜 J) (c : 𝕜)
    (he : E - D₀ = c • hidden π i) (u v : End 𝕜 J) :
    compress π i (u * (E - D₀) * v) = c • defect π i u v := by
  rw [he, defect_split]
  apply LinearMap.ext
  intro p
  change π (u (c • hidden π i (v (i p)))) = c • π (u (hidden π i (v (i p))))
  rw [map_smul, map_smul]

variable (past future : Set (End 𝕜 J))

/-- Linear reachability from prepared inputs. -/
def reachable : Submodule 𝕜 J :=
  Submodule.span 𝕜 (Set.range fun z : ↥past × P => z.1.val (i z.2))

/-- Directions left after dropping the visible reconstruction of each history. -/
def residual : Submodule 𝕜 J := (reachable i past).map (hidden π i)

/-- All tested future observations of one joint vector. -/
def observe : J →ₗ[𝕜] (↥future → P) :=
  LinearMap.pi (fun u : ↥future => π.comp u.val)

/-- Restrict observation to residuals which histories actually reach. -/
def response : ↥(residual π i past) →ₗ[𝕜] (↥future → P) :=
  (observe π future).comp (residual π i past).subtype

theorem residual_le_ker (h : π.comp i = LinearMap.id) :
    residual π i past ≤ LinearMap.ker π := by
  rintro _ ⟨x, _, rfl⟩
  exact hidden_ker π i h x

/-- If the identity is among the histories, the residuals are exactly the
reachable vectors with zero visible coordinates. -/
theorem residual_eq_inter (h : π.comp i = LinearMap.id) (h₁ : 1 ∈ past) :
    residual π i past = reachable i past ⊓ LinearMap.ker π := by
  apply le_antisymm
  · refine le_inf ?_ (residual_le_ker π i past h)
    rintro _ ⟨x, hx, rfl⟩
    apply Submodule.sub_mem _ hx
    exact Submodule.subset_span ⟨(⟨1,h₁⟩,π x), rfl⟩
  · rintro x ⟨hx, hk⟩
    refine ⟨x, hx, ?_⟩
    change x - i (π x) = x
    rw [LinearMap.mem_ker.mp hk, map_zero, sub_zero]

/-- Two reachable residuals are identified precisely when every tested future
fails to distinguish them. -/
def responseQuotient :
    (↥(residual π i past) ⧸ LinearMap.ker (response π i past future)) ≃ₗ[𝕜]
      ↥(LinearMap.range (response π i past future)) :=
  (response π i past future).quotKerEquivRange

theorem response_ker_iff (r : residual π i past) :
    r ∈ LinearMap.ker (response π i past future) ↔
    ∀ u ∈ future, π (u r.val) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hr u hu
    exact congrFun hr ⟨u,hu⟩
  · intro hr
    funext u
    exact hr u.val u.property

/-- The image is exactly the column span of the full defect table. -/
theorem response_range :
    LinearMap.range (response π i past future) =
    Submodule.span 𝕜 (Set.range fun z : ↥past × P =>
      fun u : ↥future => defect π i u.val z.1.val z.2) := by
  unfold response residual reachable
  rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span,
    Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
  apply congrArg (Submodule.span 𝕜)
  apply congrArg Set.range
  funext z u
  rw [defect_split]
  rfl

/-- The field dimension of the space of observable defect columns. -/
def responseRank : ℕ := finrank 𝕜 (LinearMap.range (response π i past future))

variable [FiniteDimensional 𝕜 J]

theorem response_rank_le_hidden (h : π.comp i = LinearMap.id) :
    responseRank π i past future ≤ finrank 𝕜 (LinearMap.ker π) :=
  (LinearMap.finrank_range_le (response π i past future)).trans
    (Submodule.finrank_mono (residual_le_ker π i past h))

theorem rank_zero_iff_invisible :
    responseRank π i past future = 0 ↔
    ∀ x ∈ reachable i past, ∀ u ∈ future, π (u (x - i (π x))) = 0 := by
  unfold responseRank
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro hr x hx u hu
    let r : residual π i past := ⟨hidden π i x, x, hx, rfl⟩
    exact congrFun (LinearMap.congr_fun hr r) ⟨u,hu⟩
  · intro hr
    apply LinearMap.ext
    intro r
    obtain ⟨x,hx,hxr⟩ := Submodule.mem_map.mp r.property
    funext u
    change π (u.val r.val) = 0
    rw [← hxr]
    exact hr x hx u.val u.property

theorem rank_zero_iff_defect :
    responseRank π i past future = 0 ↔
    ∀ u ∈ future, ∀ v ∈ past, defect π i u v = 0 := by
  unfold responseRank
  rw [Submodule.finrank_eq_zero, response_range, eq_bot_iff, Submodule.span_le]
  constructor
  · intro h u hu v hv
    apply LinearMap.ext
    intro p
    have hz := h (Set.mem_range_self (f := fun z : ↥past × P =>
      fun a : ↥future => defect π i a.val z.1.val z.2) (⟨v,hv⟩,p))
    change (fun a : ↥future => defect π i a.val v p) = 0 at hz
    exact congrFun hz ⟨u,hu⟩
  · intro h
    rintro _ ⟨z, rfl⟩
    change (fun a : ↥future => defect π i a.val z.1.val z.2) = 0
    funext u
    exact LinearMap.congr_fun (h u.val u.property z.1.val z.1.property) z.2

theorem rank_zero_iff_eraser (E D₀ : End 𝕜 J) (c : 𝕜) (hc : c ≠ 0)
    (he : E - D₀ = c • hidden π i) :
    responseRank π i past future = 0 ↔
    ∀ u ∈ future, ∀ v ∈ past, compress π i (u * (E - D₀) * v) = 0 := by
  rw [rank_zero_iff_defect]
  simp only [eraser_echo π i E D₀ c he, smul_eq_zero, hc, false_or]

/-- Rank-nullity on the reachable residuals, allowing invisible directions. -/
theorem response_rank_nullity :
    responseRank π i past future + finrank 𝕜 (LinearMap.ker (response π i past future)) =
      finrank 𝕜 (residual π i past) :=
  LinearMap.finrank_range_add_finrank_ker _

/-- With the identity available as a past and a future, the full table of
future predictions has rank equal to visible dimension plus defect rank. -/
theorem total_rank (h : π.comp i = LinearMap.id) (hp : 1 ∈ past) (hf : 1 ∈ future) :
    finrank 𝕜 ((reachable i past).map (observe π future)) =
    finrank 𝕜 P + responseRank π i past future := by
  have hs : reachable i past = LinearMap.range i ⊔ residual π i past := by
    have hir : LinearMap.range i ≤ reachable i past := by
      rintro _ ⟨p,rfl⟩
      exact Submodule.subset_span ⟨(⟨1,hp⟩,p), rfl⟩
    apply le_antisymm
    · intro x hx
      apply Submodule.mem_sup.mpr
      exact ⟨i (π x), ⟨π x,rfl⟩, hidden π i x, ⟨x,hx,rfl⟩, add_sub_cancel _ _⟩
    · rw [residual_eq_inter π i past h hp]
      exact sup_le hir inf_le_left
  let f := (observe π future).comp i
  have ev (p : P) : f p ⟨1,hf⟩ = p := LinearMap.congr_fun h p
  have hi : Function.Injective f := by
    intro p q he
    rw [← ev p, he, ev q]
  have hd : Disjoint (LinearMap.range f) (LinearMap.range (response π i past future)) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨p,rfl⟩ ⟨r,hr⟩
    have he : p = 0 := by
      rw [← ev p, ← hr]
      exact LinearMap.mem_ker.mp (residual_le_ker π i past h r.property)
    rw [he,map_zero]
  letI : FiniteDimensional 𝕜 P := FiniteDimensional.of_injective i (by
    intro p q he
    exact hi (congrArg (observe π future) he))
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f)
    (LinearMap.range (response π i past future))
  rw [hd.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hi] at hr
  rw [hs, Submodule.map_sup, ← LinearMap.range_comp]
  have he : LinearMap.range (response π i past future) =
      (residual π i past).map (observe π future) := by
    rw [response, LinearMap.range_comp, Submodule.range_subtype]
  rw [← he]
  exact hr

end Distinctions.Response
