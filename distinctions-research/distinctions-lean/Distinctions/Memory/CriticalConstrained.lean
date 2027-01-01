module

public import Distinctions.Memory.Critical
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# Critical values under simultaneous analytic equations

Neither a finite list of equations nor regularity of the common zero set
is required. Use a regular equation from the first nonvanishing jet of any
constraint. All points of the same jet stratum satisfy that equation, and
all constraints then pull back to the smaller chart. Where every constraint
is flat, the analytic identity principle makes them vanish on one common
ball, so straight lines test the full differential.
-/

noncomputable section
namespace Distinctions.Memory.Critical
open Set Filter Topology
universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type v} {g : ι → E → ℝ} {f : E → ℝ} {x : E} {S A : Set E}

private def Along (g : ι → E → ℝ) (f : E → ℝ) (x : E) :=
  ∀ c : ℝ → E, c 0 = x → DifferentiableAt ℝ c 0 →
    (∀ᶠ t in 𝓝 (0:ℝ), ∀ i, g i (c t) = 0) → HasDerivAt (fun t => f (c t)) 0 0

private theorem along_of_global
    (hA : ∀ y, y ∈ A ↔ ∀ i, g i y = 0) (hx : x ∈ A)
    (hd : ∀ c : ℝ → E, c 0 = x → DifferentiableAt ℝ c 0 →
      (∀ t, c t ∈ A) → HasDerivAt (fun t => f (c t)) 0 0) : Along g f x := by
  classical
  intro c hc hc' he
  let d (t : ℝ) := if c t ∈ A then c t else x
  have hdc : d =ᶠ[𝓝 0] c := he.mono fun t ht => if_pos ((hA _).mpr ht)
  have hm (t : ℝ) : d t ∈ A := by unfold d; split <;> assumption
  exact (hd d (hdc.eq_of_nhds.trans hc) (hc'.congr_of_eventuallyEq hdc) hm).congr_of_eventuallyEq
    (hdc.symm.fun_comp f)

private theorem Along.pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → E} {z : F} (hd : Along g f (φ z)) (hφ : AnalyticAt ℝ φ z) :
    Along (fun i => g i ∘ φ) (f ∘ φ) z := by
  intro c hc hc' he
  have hp : DifferentiableAt ℝ φ (c 0) := hc.symm ▸ hφ.differentiableAt
  exact hd (φ ∘ c) (congrArg φ hc) (hp.comp 0 hc') he

private theorem flat_constraints
    (hg : ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ (g i) y)
    (hz : ∀ i, g i x = 0)
    (hf : ∀ n : ℕ, ∀ i, iteratedFDeriv ℝ (n+1) (g i) x = 0) :
    ∀ᶠ y in 𝓝 x, ∀ i, g i y = 0 := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hg
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy i
  have h₁ : AnalyticOnNhd ℝ (g i) (Metric.ball x r) := fun a ha => hu ha i
  have he : g i =ᶠ[𝓝 x] 0 := (flat (hg.self_of_nhds i) (fun n => hf n i)).mono
    fun _ h => h.trans (hz i)
  exact h₁.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball x r).isPreconnected
    (Metric.mem_ball_self hr) he hy

private theorem Along.interior (hd : Along g f x) (ha : AnalyticAt ℝ f x)
    (hz : ∀ᶠ y in 𝓝 x, ∀ i, g i y = 0) : fderiv ℝ f x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let c (t : ℝ) := x + t • v
  have h₀ : c 0 = x := by simp [c]
  have hc : HasDerivAt c v 0 := by
    simpa [c] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have had : HasFDerivAt f (fderiv ℝ f x) (c 0) := by rw [h₀]; exact ha.differentiableAt.hasFDerivAt
  have ht : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hc.continuousAt
  exact (had.comp_hasDerivAt 0 hc).unique (hd c h₀ hc.differentiableAt (ht.eventually hz))

private theorem strata (hS : ∀ x ∈ S, ∀ i, g i x = 0) :
    S ⊆ {x ∈ S | ∀ k : ℕ, ∀ i, iteratedFDeriv ℝ (k+1) (g i) x = 0} ∪
      ⋃ k : ℕ, {x ∈ S | (∀ i, iteratedFDeriv ℝ k (g i) x = 0) ∧
        ∃ j, iteratedFDeriv ℝ (k+1) (g j) x ≠ 0} := by
  intro x hx
  by_cases h : ∀ k : ℕ, ∀ i, iteratedFDeriv ℝ (k+1) (g i) x = 0
  · exact Or.inl ⟨hx,h⟩
  right
  by_contra h'
  apply h
  suffices hu : ∀ k : ℕ, ∀ i, iteratedFDeriv ℝ k (g i) x = 0 from fun k => hu (k+1)
  intro k
  induction k with
  | zero =>
    intro i
    exact ContinuousMultilinearMap.ext fun m => by rw [iteratedFDeriv_zero_apply, hS x hx i]; rfl
  | succ k ih =>
    intro j
    by_contra hn
    exact h' (mem_iUnion.mpr ⟨k,hx,ih,j,hn⟩)

private theorem constrained_aux (ι : Type v) (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n → ∀ (g : ι → E → ℝ) (f : E → ℝ) (S : Set E),
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∀ i, AnalyticAt ℝ (g i) y) →
      (∀ x ∈ S, ∀ i, g i x = 0) →
      (∀ x ∈ S, AnalyticAt ℝ f x) → (∀ x ∈ S, Along g f x) →
      (f '' S).Countable := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ hdim g f S hg hS ha hd
    letI : ProperSpace E := FiniteDimensional.proper_real E
    refine Set.Countable.mono (image_mono (f:=f) (strata hS)) ?_
    rw [image_union, image_iUnion]
    refine Set.Countable.union ?_ (countable_iUnion fun k => ?_)
    · apply countable_image (fun x hx => ha x hx.1)
      intro x hx
      exact (hd x hx.1).interior (ha x hx.1) (flat_constraints (hg x hx.1) (hS x hx.1) hx.2)
    · apply countable_of_local
      intro x hx
      obtain ⟨j,hj⟩ := hx.2.2
      obtain ⟨p,hpa,hpn,hpz⟩ := regular_equation ((hg x hx.1).self_of_nhds j) hj
      obtain ⟨W,φ,hW,hφ⟩ := chart hpa hpn
      let T := {z : W | φ z ∈ S ∧ AnalyticAt ℝ φ z}
      have hl : Module.finrank ℝ W < n := hW.trans_eq hdim
      have hc : ((f ∘ φ) '' T).Countable := by
        apply ih _ hl W rfl (fun i => g i ∘ φ)
        · intro z hz
          filter_upwards [hz.2.eventually_analyticAt, hz.2.continuousAt.eventually (hg _ hz.1)]
            with w hw hgw i
          exact (hgw i).comp hw
        · exact fun z hz => hS _ hz.1
        · exact fun z hz => (ha _ hz.1).comp hz.2
        · exact fun z hz => (hd _ hz.1).pullback hz.2
      refine ⟨{y | p y = 0 → ∃ z, φ z = y ∧ AnalyticAt ℝ φ z}, hφ, hc.mono ?_⟩
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hza⟩ := hy.2 (hpz _ (hy.1.2.1 j))
      exact ⟨z,⟨hz.symm ▸ hy.1.1,hza⟩,congrArg f hz⟩

/-- A curve test inside an analytic set suffices for countability of the
scalar values on any subset of tested points. The ambient derivative need
not vanish, and the family of defining equations may be uncountable. -/
theorem countable_constrained [FiniteDimensional ℝ E] (g : ι → E → ℝ)
    (hg : ∀ i x, AnalyticAt ℝ (g i) x) (hA : ∀ x, x ∈ A ↔ ∀ i, g i x = 0)
    (hS : S ⊆ A) (ha : ∀ x ∈ S, AnalyticAt ℝ f x)
    (hd : ∀ x ∈ S, ∀ c : ℝ → E, c 0 = x → DifferentiableAt ℝ c 0 →
      (∀ t, c t ∈ A) → HasDerivAt (fun t => f (c t)) 0 0) :
    (f '' S).Countable :=
  constrained_aux ι _ E rfl g f S (fun _ _ => Eventually.of_forall fun y i => hg i y)
    (fun x hx => (hA x).mp (hS hx)) ha (fun x hx => along_of_global hA (hS hx) (hd x hx))

end Distinctions.Memory.Critical
