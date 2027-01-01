module

public import Distinctions.Memory.BranchSelector

@[expose] public section

/-!
# Analytic continuation for an operational reader

The ambient variables are matrix entries, so off a calibrated gate the
answer need not be a preparation. At a neighboring rank-one filter the
nonzero eigenvalue and normalization identify the answer exactly.
-/

noncomputable section
namespace Distinctions.Memory.Reader
open Filter Topology ContDiff Branch

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ J] {K : Body V} {H : Body J} {D : Pair K H}
  (R : Reader D) {x : V}

/-- Both functions live on an open neighborhood in the full matrix
space. A single pair of functions works for all the gate paths. -/
theorem analytic_branch (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (hrank : ∀ w, R.restore w = R.effect w • x) :
    ∃ (ξ : Op J × Op J → V) (μ : Op J × Op J → ℝ),
      AnalyticAt ℝ ξ (point R.gate) ∧ AnalyticAt ℝ μ (point R.gate) ∧
      ξ (point R.gate) = x ∧ μ (point R.gate) = 1 ∧
      (∀ᶠ z in 𝓝 (point R.gate), K.u (ξ z) = 1 ∧ μ z ≠ 0 ∧
        R.matrix z (ξ z) = μ z • ξ z ∧
        ∀ (y : V) (l : V →ₗ[ℝ] ℝ), K.u y = 1 →
          (∀ w, R.matrix z w = l w • y) → ξ z = y) ∧
      ∀ (C : ℝ → Gate H) (B F : Op J),
        Separates K → C 0 = R.gate → HasDerivAt (moving C) F 0 → HasDerivAt (undo C) B 0 →
        (∀ t, K.Positive ((D.left - R.retain) ((C t).U (D.prod x R.blank)))) →
        HasDerivAt (fun t => ξ (point (C t))) (R.velocity x B F) 0 := by
  letI := FiniteDimensional.complete ℝ V
  let u := LinearMap.toContinuousLinearMap K.u
  let e := LinearMap.toContinuousLinearMap R.effect
  let m := R.matrix (point R.gate)
  have he : e x = 1 := by
    change R.effect x = 1
    simp [effect,hr,R.hit]
  obtain ⟨v,hv,hv₀,hlocal⟩ := Branch.exists_analytic u m x e (K.normed hx) he hrank
  let p (N : Op V) := u (N (v N))
  have hp : ContDiffAt ℝ ω p m :=
    u.contDiff.contDiffAt.comp m (contDiffAt_id.clm_apply hv.contDiffAt)
  have hp₀ : p m = 1 := by
    change u (R.restore (v m)) = 1
    rw [hv₀,R.restored hx hr]
    exact K.normed hx
  have hg := R.regular_matrix (point R.gate)
  refine ⟨v ∘ R.matrix, p ∘ R.matrix, hv.comp hg.analyticAt, hp.analyticAt.comp hg.analyticAt,
    hv₀,hp₀,?_,?_⟩
  · filter_upwards [hg.continuousAt.eventually hlocal] with z hz
    refine ⟨hz.1,hz.2.1,hz.2.2,?_⟩
    intro y l hu hl
    exact matching u (R.matrix z) y (LinearMap.toContinuousLinearMap l)
      hz.1 hz.2.1 hz.2.2 hu hl
  intro C B F hs h₀ hf hb hn
  obtain ⟨L,hL⟩ := R.matrix_deriv hf hb
  let N (t : ℝ) := R.matrix (point (C t))
  have hz : N 0 = m := by unfold N; rw [h₀]
  have hv' := (hv.differentiableAt.hasFDerivAt)
  have hp' := (hp.differentiableAt (by simp)).hasFDerivAt
  rw [← hz] at hv' hp'
  have hξ := hv'.comp_hasDerivAt 0 hL
  have hμ := hp'.comp_hasDerivAt 0 hL
  have hξ₀ : v (N 0) = x := hz ▸ hv₀
  have hμ₀ : p (N 0) = 1 := hz ▸ hp₀
  have hnear := hL.continuousAt.eventually (show ∀ᶠ M in 𝓝 (N 0),
      u (v M) = 1 ∧ u (M (v M)) ≠ 0 ∧ M (v M) = u (M (v M)) • v M from hz ▸ hlocal)
  have h := R.eigen_velocity hs hx hr h₀ hf hb hn hrank hξ hξ₀ hμ hμ₀
    (hnear.mono fun _ h => h.1) (hnear.mono fun _ h => h.2.2)
  rw [← h]
  exact hξ

end Distinctions.Memory.Reader
