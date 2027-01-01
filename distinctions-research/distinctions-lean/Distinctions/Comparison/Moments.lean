module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# A metric from second moments of a finite-dimensional norm ball

This gives an alternative to the compact-group averaging argument in
*When Observers Compare*, §§6–7. We integrate products of linear
functionals over the unit ball of a finite span. For a norm-one
functional attaining one, translating a smaller ball in two opposite
directions gives a uniform lower bound on its second moment.
-/

noncomputable section
namespace Distinctions.Comparison
open MeasureTheory Metric Module
open scoped ENNReal

namespace Moments
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
  (l r : W →ₗ[ℝ] ℝ)

local instance properW : ProperSpace W := FiniteDimensional.proper ℝ W

def mass := μ.real (closedBall (0:W) 1)

def moment := ∫ x in closedBall (0:W) 1, l x * r x ∂μ

omit [BorelSpace W] in
theorem mass_pos : 0 < mass μ :=
  ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne'
    measure_closedBall_lt_top.ne

theorem integrable (x : W) (s : ℝ) :
    IntegrableOn (fun y => l y * r y) (closedBall x s) μ :=
  ContinuousOn.integrableOn_compact (isCompact_closedBall x s)
    (l.continuous_of_finiteDimensional.mul r.continuous_of_finiteDimensional).continuousOn

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ W] [BorelSpace W] in
theorem swap : moment μ l r = moment μ r l := by
  unfold moment
  simp_rw [mul_comm (l _) (r _)]

theorem upper (hl : ∀ x, |l x| ≤ ‖x‖) : moment μ l l ≤ mass μ := by
  have h := setIntegral_mono_on (integrable μ l l 0 1)
    (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (continuous_const (y := (1:ℝ))).continuousOn)
    measurableSet_closedBall (by
      intro x hx
      have h := (hl x).trans (mem_closedBall_zero_iff.mp hx)
      exact (show l x * l x ≤ 1 from by nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]))
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

private theorem shift {s : ℝ} (v : W) (hv : ‖v‖ + s ≤ 1) :
    (∫ x in closedBall (0:W) s, l (x+v) * l (x+v) ∂μ) ≤ moment μ l l := by
  have he : (fun x => x+v) ⁻¹' closedBall v s = closedBall (0:W) s := by
    ext x
    simp [mem_closedBall,dist_eq_norm]
  have h := (measurePreserving_add_right μ v).setIntegral_preimage_emb
    (MeasurableEquiv.addRight v).measurableEmbedding (fun x => l x * l x) (closedBall v s)
  rw [he] at h
  refine h.le.trans (setIntegral_mono_set (integrable μ l l 0 1)
    (Filter.Eventually.of_forall fun x => mul_self_nonneg _) (Filter.Eventually.of_forall ?_))
  intro x hx
  apply mem_closedBall.mpr
  exact (dist_triangle x v 0).trans (by rw [dist_zero_right]; linarith [mem_closedBall.mp hx])

theorem lower (v : W) (hv : ‖v‖ ≤ 1) (hl : l v = 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (1-s)^2 * s^(finrank ℝ W) * mass μ ≤ moment μ l l := by
  let u := (1-s) • v
  have hu : ‖u‖ + s ≤ 1 := by
    rw [show u = (1-s) • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]
    nlinarith
  have hl' : l u = 1-s := by simp [u,hl]
  have hpos := shift μ l u hu
  have hneg := shift μ l (-u) (by rwa [norm_neg])
  let B := closedBall (0:W) s
  let g (v x : W) := l (x+v) * l (x+v)
  have hint (v : W) : IntegrableOn (g v) B μ := by
    have h : Continuous (fun x => l (x+v)) :=
      l.continuous_of_finiteDimensional.comp (continuous_id.add continuous_const)
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (h.mul h).continuousOn
  have he : (∫ _ in B, 2*(1-s)^2 ∂μ) ≤ ∫ x in B, g u x + g (-u) x ∂μ := by
    apply setIntegral_mono_on
      (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) continuous_const.continuousOn)
      ((hint u).add (hint (-u))) measurableSet_closedBall
    intro x _
    simp only [Pi.add_apply,g,map_add,map_neg,hl']
    nlinarith [sq_nonneg (l x)]
  rw [integral_add (hint u) (hint (-u)),setIntegral_const,smul_eq_mul] at he
  have hboth := he.trans (add_le_add hpos hneg)
  unfold B at hboth
  rw [Measure.addHaar_real_closedBall' μ _ hs.le] at hboth
  unfold mass
  linarith

/-- A norm-preserving involution has determinant of absolute value one,
so the same Haar measure works for every pulse. -/
theorem invariant (R : W →ₗ[ℝ] W) (hR : Function.Involutive R)
    (hiso : ∀ x, ‖R x‖ = ‖x‖) :
    (∫ x in closedBall (0:W) 1, l (R x) * r (R x) ∂μ) = moment μ l r := by
  have hc : R.comp R = LinearMap.id := LinearMap.ext hR
  have hd : R.det ^ 2 = 1 := by rw [sq,← LinearMap.det_comp,hc,LinearMap.det_id]
  have he : |R.det| = 1 := by nlinarith [sq_abs R.det,abs_nonneg R.det]
  have hh : MeasurePreserving R μ μ := by
    refine ⟨R.continuous_of_finiteDimensional.measurable,?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ
      (show R.det ≠ 0 by intro hz; simp [hz] at he),abs_inv,he,inv_one,ENNReal.ofReal_one,one_smul]
  have emb : MeasurableEmbedding R :=
    (LinearEquiv.ofInvolutive R hR).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h := hh.setIntegral_preimage_emb emb (fun x => l x * r x) (closedBall 0 1)
  have hpre : R ⁻¹' closedBall 0 1 = closedBall (0:W) 1 := by
    ext x
    simp only [Set.mem_preimage,mem_closedBall_zero_iff,hiso]
  rw [hpre] at h
  exact h

theorem project (R : W →ₗ[ℝ] W) (hR : Function.Involutive R)
    (hiso : ∀ x, ‖R x‖ = ‖x‖) (a : ℝ)
    (hl : ∀ x, l (R x) = 2*a*r x - l x) (hr : ∀ x, r (R x) = r x) :
    moment μ l r = a * moment μ r r := by
  have h := invariant μ l r R hR hiso
  have he (x : W) : l (R x) * r (R x) = 2*a*(r x * r x) - l x * r x := by
    rw [hl,hr]; ring
  simp_rw [he] at h
  rw [integral_sub ((integrable μ r r 0 1).const_mul _) (integrable μ l r 0 1),
    integral_const_mul] at h
  unfold moment at *
  linarith

end Moments
end Distinctions.Comparison
