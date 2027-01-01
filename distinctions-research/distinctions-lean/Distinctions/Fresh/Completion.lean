module

public import Distinctions.Memory.Onset

@[expose] public section

/-!
# Completing a two-sided channel path by taking powers

This lemma is about body automorphisms. It makes no claim that the
limit gate is one of the permitted controls. It records the pointwise
limit as well as the derivative so that product relations pass to the
limit without a choice of coordinates for correlated states.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch NormedSpace Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem complete_channel {K : Body V} (hc : IsCompact K.K) (L : ℝ → V →ₗ[ℝ] V)
    (h₀ : L 0 = LinearMap.id) (hs : ∀ t x, x ∈ K.K → L t x ∈ K.K)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => L t x) 0) :
    ∃ c : ℝ → Gate K, c 0 = Gate.identity K ∧
      (∀ t x, Tendsto (fun n : ℕ => (LinearMap.toContinuousLinearMap (L (t / n)) ^ n) x)
        atTop (𝓝 ((c t).U x))) ∧
      ∀ x w, HasDerivAt (fun t => L t x) w 0 → HasDerivAt (fun t => (c t).U x) w 0 := by
  letI := FiniteDimensional.complete ℝ V
  let A := fun t => LinearMap.toContinuousLinearMap (L t)
  let B := deriv A 0
  let E := fun t : ℝ => exp ℝ (t • B)
  have hi : A 0 = 1 := by unfold A; rw [h₀]; rfl
  have ha : HasDerivAt A B 0 := (Flow.operator_diff L hd).hasDerivAt
  have hlim (t : ℝ) (x : V) : Tendsto (fun n : ℕ => (A (t / n) ^ n) x)
      atTop (𝓝 (E t x)) := by
    have h : Continuous (fun a : Op V => a x) := continuous_id.clm_apply continuous_const
    exact h.continuousAt.tendsto.comp (Flow.powers hi ha t)
  have hv (t : ℝ) (x : V) (hx : x ∈ K.K) : E t x ∈ K.K := by
    apply hc.isClosed.mem_of_tendsto (hlim t x)
    have hp (u : ℝ) (n : ℕ) : (A u ^ n) x ∈ K.K := by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ',ContinuousLinearMap.mul_apply]
        exact hs u _ ih
    exact Eventually.of_forall fun n => hp _ n
  have hinv (t : ℝ) (x : V) : E t (E (-t) x) = x := by
    rw [← ContinuousLinearMap.mul_apply]
    unfold E
    rw [neg_smul,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
    rfl
  let c (t : ℝ) : Gate K :=
    { U := { (E t).toLinearMap with
             invFun := E (-t)
             left_inv := fun x => by simpa only [neg_neg] using hinv (-t) x
             right_inv := hinv t }
      fwd := hv t _
      back := hv (-t) _ }
  refine ⟨c,Gate.eq_of_apply (fun x => ?_),hlim,?_⟩
  · change E 0 x = x
    simp [E]
  intro x w hw
  have h := ha.clm_apply (hasDerivAt_const (0:ℝ) x)
  simp only [map_zero,add_zero] at h
  have hbx : B x = w := h.unique hw
  have he : HasDerivAt E B 0 := by simpa [E] using hasDerivAt_exp_smul_const B (0:ℝ)
  change HasDerivAt (fun t => E t x) w 0
  simpa only [map_zero,add_zero,hbx] using he.clm_apply (hasDerivAt_const (0:ℝ) x)

end Distinctions.Memory.Derivation
