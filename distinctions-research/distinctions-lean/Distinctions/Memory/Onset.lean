module

public import Distinctions.Memory.Leakage
public import Distinctions.Memory.Moving
public import Distinctions.Memory.MotionLift
public import Distinctions.Memory.Spectator

@[expose] public section

/-!
# A one-parameter interaction with a quadratic signal

Fix a reader with different residuals. Apply the new pair flow to
the same product at all times. Its output is nonproduct at every
sufficiently small nonzero time. The retained branch measures a vector
whose quadratic coefficient is a positive multiple of the old trace.
-/
noncomputable section
namespace Distinctions.Memory.Registration
open Filter Topology Module Branch
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D) {S : Set (Op J)}

theorem onset (h : P.Spectator S) (hd : 2 ≤ finrank ℝ K.Dir)
    {R : Reader D} (hR : P.access.available R) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s)
    (ht : D.left (R.run x) ≠ D.left (R.run y)) :
    ∃ (F : ℝ → P.controls.Carrier) (κ : ℝ), Continuous F ∧ F 0 = 1 ∧
      (∀ s t, F (s+t) = F s * F t) ∧ 0 < κ ∧
      let z := fun t => (F t).val.U (D.prod (D.left (R.run x)) R.r)
      Tendsto (fun t => (1 - R.test (D.right (z t))) / t^2) (𝓝[≠] 0) (𝓝 κ) ∧
      Tendsto (fun t => (t^2)⁻¹ • R.retain (z t - D.prod (D.left (z t)) (D.right (z t))))
        (𝓝[≠] 0) (𝓝 (κ • (D.left (R.run x) - D.left (R.run y)))) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), z t ≠ D.prod (D.left (z t)) (D.right (z t)) := by
  obtain ⟨c,w,hc,h₀,hm,hadd,hw,hv,hbd⟩ := P.moves hd ⟨hx,(R.endpoints hx hy hr hs).1⟩
  obtain ⟨f,hf,hf₀,hfa,hfp⟩ := P.lift_flow (P.first_wire h) c hc h₀ hm hadd
  let C : P.controls.Carrier := ⟨R.gate,P.permitted R hR⟩
  let F := fun t => C * f t * C⁻¹
  have hz (t : ℝ) : (F t).val.U (D.prod (D.left (R.run x)) R.r) = R.run (c t x) := by
    rw [← R.yes_product hx hr]
    change R.gate.U ((f t).val.U (R.gate.U.symm (R.gate.U (D.prod x R.blank)))) = _
    rw [LinearEquiv.symm_apply_apply,hfp]
    rfl
  obtain ⟨Q⟩ := P.ball
  have he : c 0 x = x := by rw [h₀]; rfl
  obtain ⟨κ,hk,hl,hp⟩ := R.quadratic_leakage Q hx hy hr hs he hv hw hbd
  refine ⟨F,κ,(continuous_const.mul hf).mul continuous_const,by simp [F,hf₀],?_,hk,?_⟩
  · intro s t
    simp [F,hfa,mul_assoc]
  dsimp only
  simp only [hz]
  refine ⟨hl,?_,hp.mono fun t hp' =>
    P.uncertain_nonproduct hR hx hy hr hs (hbd t).1 hp'.1 hp'.2 ht⟩
  have hlim : Tendsto (fun t => R.effect (c t x)) (𝓝[≠] 0) (𝓝 1) := by
    have he' : R.effect x = 1 := (congrArg R.test hr).trans R.hit
    have h' := (R.effect.continuous_of_finiteDimensional.continuousAt.comp hv.continuousAt).tendsto
    simp only [Function.comp_apply,he,he'] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have hprod := hlim.mul hl
  rw [one_mul] at hprod
  apply (hprod.smul (tendsto_const_nhds (x:=D.left (R.run x) - D.left (R.run y)))).congr'
  filter_upwards with t
  change _ = (t^2)⁻¹ • R.traceGap (c t x)
  rw [P.trace_gap hR hx hy hr hs (hbd t).1,smul_smul]
  congr 1
  ring

end Distinctions.Memory.Registration
