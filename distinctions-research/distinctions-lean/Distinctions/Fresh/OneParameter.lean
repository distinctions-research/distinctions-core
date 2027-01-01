module

public import Distinctions.Memory.Onset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# A continuous real one-parameter group has an infinitesimal generator

Average a short interval. The average is near identity and hence a unit.
Multiplication by that unit converts the curve to a difference of two
primitives. This argument works in an arbitrary real Banach algebra.
-/
noncomputable section
namespace Distinctions.Memory.Derivation
open Branch Filter Topology MeasureTheory NormedSpace

theorem one_parameter_diff {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : ℝ → A) (hc : Continuous c) (h₀ : c 0 = 1) (hadd : ∀ s t, c (s+t) = c s * c t) :
    Differentiable ℝ c := by
  let g (t : ℝ) := ∫ s in (0:ℝ)..t, c s
  have hg (t : ℝ) : HasDerivAt g (c t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hg₀ : g 0 = 0 := by simp [g]
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • g t) (𝓝[>] 0) (𝓝 (1:A)) := by
    simpa only [zero_add,hg₀,sub_zero,h₀] using (hg 0).tendsto_slope_zero_right
  obtain ⟨δ,u,hu⟩ := (hlim.eventually (Units.isOpen.eventually_mem isUnit_one)).exists
  have he (t : ℝ) : c t * g δ = g (t+δ) - g t := by
    have hh := (ContinuousLinearMap.mul ℝ A (c t)).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ:=volume) 0 δ)
    simp only [ContinuousLinearMap.mul_apply',← hadd,intervalIntegral.integral_comp_add_left,
      add_zero] at hh
    unfold g
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (t+δ))
      (hc.intervalIntegrable 0 t)]
    exact hh.symm
  have hc' : c = fun t => (δ⁻¹ • (g (t+δ) - g t)) * ↑u⁻¹ := by
    funext t
    rw [← he,← mul_smul_comm,← hu,mul_assoc,Units.mul_inv,mul_one]
  have hgd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  rw [hc']
  exact (((hgd.comp (differentiable_id.add_const δ)).sub hgd).const_smul δ⁻¹).mul_const _

theorem one_parameter_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : ℝ → A) (hc : Continuous c) (h₀ : c 0 = 1) (hadd : ∀ s t, c (s+t) = c s * c t)
    (t : ℝ) : c t = exp ℝ (t • deriv c 0) := by
  have hn (r : ℝ) (n : ℕ) : c ((n:ℝ)*r) = c r ^ n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,hadd,ih,pow_succ]
  have hl := Flow.powers h₀ ((one_parameter_diff c hc h₀ hadd 0).hasDerivAt) t
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
  rw [← hn,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup J]
  [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

theorem flow_diff (P : Registration D) (F : ℝ → P.controls.Carrier) (hf : Continuous F)
    (h₀ : F 0 = 1) (hadd : ∀ s t, F (s+t) = F s * F t) :
    DifferentiableAt ℝ (fun t => (P.controls.point (F t)).1) 0 := by
  letI := FiniteDimensional.complete ℝ J
  apply one_parameter_diff (fun t => (P.controls.point (F t)).1) (P.controls.embedding.continuous.fst.comp hf) _ _ 0
  · dsimp only; rw [h₀]; rfl
  · intro s t
    dsimp only
    rw [hadd]
    rfl

end Distinctions.Memory.Derivation
