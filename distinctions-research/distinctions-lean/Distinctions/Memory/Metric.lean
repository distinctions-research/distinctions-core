module

public import Distinctions.Memory.MetricForm
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section

/-!
# A Euclidean metric made from the polar of the preparations

What a Memory Must Do §11. Pullback by every reversible gate preserves
the compact polar body. Since that body has finite, nonzero volume,
the pullback preserves volume as well. Integrating products of linear
functionals over the polar now gives a single invariant metric.
-/

noncomputable section
namespace Distinctions.Memory
open MeasureTheory Metric Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (K : Body V)

namespace Body

def polar := {l : V →L[ℝ] ℝ | ∀ x ∈ K.K, |l x| ≤ 1}

theorem compact_polar : IsCompact K.polar := by
  let E : (V →L[ℝ] ℝ) →ₗ[ℝ] (K.K → ℝ) :=
    { toFun := fun l x => l x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective E := by
    intro a b hab
    exact LinearMap.ext_on K.spans fun x hx => congrFun hab ⟨x,hx⟩
  have he : K.polar = E ⁻¹' Set.univ.pi (fun _ : K.K => Set.Icc (-1:ℝ) 1) := by
    ext l
    constructor
    · exact fun h x _ => abs_le.mp (h x x.2)
    · exact fun h x hx => abs_le.mpr (h ⟨x,hx⟩ (Set.mem_univ _))
  rw [he]
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)).isCompact_preimage
    (isCompact_univ_pi (fun _ => isCompact_Icc))

omit [FiniteDimensional ℝ V] in
theorem ball_in_polar (hc : IsCompact K.K) :
    ∃ r : ℝ, 0 < r ∧ ball (0:V →L[ℝ] ℝ) r ⊆ K.polar := by
  obtain ⟨M,hM⟩ := hc.isBounded.exists_norm_le
  let L := max M 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨L⁻¹,by positivity,?_⟩
  intro l hl x hx
  rw [mem_ball_zero_iff] at hl
  rw [← Real.norm_eq_abs]
  exact (l.le_opNorm x).trans ((mul_le_mul hl.le ((hM x hx).trans (le_max_left M 1))
    (norm_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ hL.ne'))

variable {K}

def pull (C : Gate K) : (V →L[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ) where
  toFun l := l.comp C.U.toContinuousLinearEquiv.toContinuousLinearMap
  invFun l := l.comp C.U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv l := by
    ext x
    change l (C.U (C.U.symm x)) = l x
    rw [C.U.apply_symm_apply]
  right_inv l := by
    ext x
    change l (C.U.symm (C.U x)) = l x
    rw [C.U.symm_apply_apply]

theorem polar_pull (C : Gate K) : (pull C) ⁻¹' K.polar = K.polar := by
  ext l
  constructor
  · intro h x hx
    have h' : |l (C.U (C.U.symm x))| ≤ 1 := h _ (C.back hx)
    rwa [C.U.apply_symm_apply] at h'
  · exact fun h x hx => h _ (C.fwd hx)

variable [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
  (μ : Measure (V →L[ℝ] ℝ)) [μ.IsAddHaarMeasure]

theorem measure_pull (hc : IsCompact K.K) (C : Gate K) :
    MeasurePreserving (pull C) μ μ := by
  obtain ⟨r,hr,hs⟩ := K.ball_in_polar hc
  have hp : 0 < μ K.polar := μ.measure_pos_of_mem_nhds (Filter.mem_of_superset (ball_mem_nhds _ hr) hs)
  have hm := (pull C).toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hm,?_⟩
  have hd : (pull C).toLinearMap.det ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hd
  have he := congrArg (fun ν : Measure (V →L[ℝ] ℝ) => ν K.polar) h
  dsimp only at he
  rw [Measure.map_apply hm K.compact_polar.measurableSet,LinearEquiv.coe_coe,polar_pull,
    Measure.smul_apply,smul_eq_mul] at he
  have h₁ := (ENNReal.mul_left_inj hp.ne' K.compact_polar.measure_lt_top.ne).mp
    (he.symm.trans (one_mul _).symm)
  rwa [h₁, one_smul] at h

variable (K)

def moment (x y : V) := ∫ l in K.polar, l x * l y ∂μ

omit [FiniteDimensional ℝ V] [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)] in
private theorem ev (x : V) : Continuous (fun l : V →L[ℝ] ℝ => l x) :=
  continuous_id.clm_apply continuous_const

theorem moment_integrable (x y : V) :
    IntegrableOn (fun l : V →L[ℝ] ℝ => l x * l y) K.polar μ :=
  ContinuousOn.integrableOn_compact K.compact_polar ((ev x).mul (ev y)).continuousOn

omit [FiniteDimensional ℝ V] [BorelSpace (V →L[ℝ] ℝ)] [μ.IsAddHaarMeasure] in
theorem moment_swap (x y : V) : K.moment μ x y = K.moment μ y x := by
  unfold moment
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun l => mul_comm (l x) (l y)

theorem moment_pos (hc : IsCompact K.K) (x : V) (hx : x ≠ 0) : 0 < K.moment μ x x := by
  obtain ⟨r,hr,hs⟩ := K.ball_in_polar hc
  obtain ⟨g,hg,he⟩ := exists_dual_vector ℝ x hx
  let t := (r/2) • g
  have ht : t ∈ ball (0:V →L[ℝ] ℝ) r := by
    unfold t
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (norm_smul_le (r/2) g) ?_
    rw [hg,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have hp : t x ≠ 0 := by
    simp only [t, ContinuousLinearMap.smul_apply,smul_eq_mul,he,RCLike.ofReal_real_eq_id,id_eq]
    exact mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hx)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => mul_self_nonneg _) (K.moment_integrable μ x x)).mpr
  exact μ.measure_pos_of_mem_nhds (x:=t) (Filter.inter_mem
    (((ev x).mul (ev x)).continuousAt.eventually_ne (mul_ne_zero hp hp))
    (Filter.mem_of_superset (isOpen_ball.mem_nhds ht) hs))

theorem moment_invariant (hc : IsCompact K.K) (C : Gate K) (x y : V) :
    K.moment μ (C.U x) (C.U y) = K.moment μ x y := by
  have emb : MeasurableEmbedding (pull C) :=
    (pull C).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h := (measure_pull μ hc C).setIntegral_preimage_emb emb
    (fun l => l x * l y) K.polar
  rw [polar_pull] at h
  exact h

theorem moment_add (x y z : V) :
    K.moment μ x (y+z) = K.moment μ x y + K.moment μ x z := by
  unfold moment
  simp only [map_add,mul_add]
  exact integral_add (K.moment_integrable μ x y) (K.moment_integrable μ x z)

omit [FiniteDimensional ℝ V] [BorelSpace (V →L[ℝ] ℝ)] [μ.IsAddHaarMeasure] in
theorem moment_smul (x : V) (r : ℝ) (y : V) :
    K.moment μ x (r • y) = r • K.moment μ x y := by
  unfold moment
  simp only [map_smul,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun l => mul_left_comm (l x) r (l y)

def momentForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := K.moment μ x
      map_add' := K.moment_add μ x
      map_smul' := K.moment_smul μ x }
  map_add' x y := by
    ext z
    change K.moment μ (x+y) z = K.moment μ x z + K.moment μ y z
    rw [K.moment_swap μ _ z, K.moment_add, K.moment_swap μ z x, K.moment_swap μ z y]
  map_smul' r x := by
    ext z
    change K.moment μ (r • x) z = r • K.moment μ x z
    rw [K.moment_swap μ _ z, K.moment_smul, K.moment_swap μ z x]

/-- The polar is defined from preparations alone, so all the gates
preserve the very same Euclidean form. -/
def invariantForm (hc : IsCompact K.K) : InvariantForm K := by
  letI : MeasurableSpace (V →L[ℝ] ℝ) := borel _
  letI : BorelSpace (V →L[ℝ] ℝ) := ⟨rfl⟩
  letI : ProperSpace (V →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  let m : Measure (V →L[ℝ] ℝ) := Measure.addHaar
  exact ⟨K.momentForm m, K.moment_swap m, K.moment_pos m hc, K.moment_invariant m hc⟩

end Body
end Distinctions.Memory
