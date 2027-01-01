module

public import Distinctions.Memory.Metric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Infinitesimal rigidity without exponentiating channels

For any two-sided differentiable path of local channels through the
identity, the pullback shrinks the polar into itself. Its change of
volume is stationary, as is the change of each nonnegative second
moment after the volume correction. Therefore the first variation of
the Euclidean quadratic form from Metric is zero. No physical inverses
of the channels, or limits of repeated circuits, are required.
-/

noncomputable section
namespace Distinctions.Memory

open MeasureTheory Topology Filter Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace Body

def transpose : (V →ₗ[ℝ] V) →ₗ[ℝ] ((V →L[ℝ] ℝ) →ₗ[ℝ] (V →L[ℝ] ℝ)) where
  toFun L :=
    { toFun := fun l => l.comp (LinearMap.toContinuousLinearMap L)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' L M := by
    ext l z
    exact l.map_add (L z) (M z)
  map_smul' r L := by
    ext l z
    exact l.map_smul r (L z)

theorem transpose_id : transpose (LinearMap.id : V →ₗ[ℝ] V) = LinearMap.id := by
  ext l x
  rfl

theorem det_diff (L : ℝ → V →ₗ[ℝ] V)
    (hL : ∀ z, DifferentiableAt ℝ (fun t => L t z) 0) :
    DifferentiableAt ℝ (fun t => (transpose (L t)).det) 0 := by
  let b := finBasis ℝ (V →L[ℝ] ℝ)
  let c := finBasis ℝ V
  have elem (i j : Fin (finrank ℝ (V →L[ℝ] ℝ))) :
      DifferentiableAt ℝ (fun t => LinearMap.toMatrix b b (transpose (L t)) i j) 0 := by
    let e : (Fin (finrank ℝ V) → V) →ₗ[ℝ] ℝ :=
      b.coord i ∘ₗ (LinearMap.applyₗ (R:=ℝ) (b j)) ∘ₗ transpose ∘ₗ (c.constr ℝ).toLinearMap
    let p (t : ℝ) (k : Fin (finrank ℝ V)) := L t (c k)
    have hf : DifferentiableAt ℝ p 0 := differentiableAt_pi.mpr (fun k => hL _)
    have he : (fun t => LinearMap.toMatrix b b (transpose (L t)) i j) =
        (LinearMap.toContinuousLinearMap e) ∘ p := by
      funext t
      change _ = b.coord i (transpose (c.constr ℝ (fun k => L t (c k))) (b j))
      rw [c.constr_self,LinearMap.toMatrix_apply]
      rfl
    rw [he]
    exact (LinearMap.toContinuousLinearMap e).differentiableAt.comp _ hf
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
  exact DifferentiableAt.sum fun σ _ =>
    (differentiableAt_const _).mul (DifferentiableAt.finset_prod fun i _ => elem (σ i) i)

variable (K : Body V) [MeasurableSpace (V →L[ℝ] ℝ)] [BorelSpace (V →L[ℝ] ℝ)]
  (μ : Measure (V →L[ℝ] ℝ)) [μ.IsAddHaarMeasure]

theorem integral_pull_le (L : V →ₗ[ℝ] V) (hL : ∀ z ∈ K.K, L z ∈ K.K)
    (hd : 0 < (transpose L).det) (f : (V →L[ℝ] ℝ) → ℝ)
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∫ l in K.polar, f (transpose L l) ∂μ) ≤
      (transpose L).det⁻¹ * ∫ l in K.polar, f l ∂μ := by
  let T := transpose L
  have ht : Continuous T := T.continuous_of_finiteDimensional
  have hi : Function.Injective T := (T.equivOfDetNeZero hd.ne').injective
  have hs : T '' K.polar ⊆ K.polar := by
    rintro _ ⟨l,hl,rfl⟩ z hz
    exact hl _ (hL _ hz)
  have hm := (K.compact_polar.image ht).measurableSet
  have h := setIntegral_map (μ:=μ) (g:=T) hm hf.aestronglyMeasurable ht.aemeasurable
  rw [Set.preimage_image_eq _ hi,Measure.map_linearMap_addHaar_eq_smul_addHaar μ hd.ne',
    abs_of_pos (inv_pos.mpr hd),Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le),smul_eq_mul] at h
  refine h.symm.le.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd.le))
  exact setIntegral_mono_set (hf.continuousOn.integrableOn_compact K.compact_polar)
    (Eventually.of_forall hp) (Eventually.of_forall fun _ h => hs h)

include μ in
theorem volume_ratio (hc : IsCompact K.K) (L : V →ₗ[ℝ] V)
    (hL : ∀ z ∈ K.K, L z ∈ K.K) (hd : 0 < (transpose L).det) :
    1 ≤ (transpose L).det⁻¹ := by
  obtain ⟨r,hr,hs⟩ := K.ball_in_polar hc
  have hp : 0 < μ K.polar := μ.measure_pos_of_mem_nhds
    (mem_of_superset (Metric.ball_mem_nhds _ hr) hs)
  have hp' : 0 < μ.real K.polar := ENNReal.toReal_pos hp.ne' K.compact_polar.measure_lt_top.ne
  have h := K.integral_pull_le μ L hL hd (fun _ => 1) continuous_const (fun _ => zero_le_one)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hp'

theorem moment_bound (L : V →ₗ[ℝ] V) (hL : ∀ z ∈ K.K, L z ∈ K.K)
    (hd : 0 < (transpose L).det) (x : V) :
    K.moment μ (L x) (L x) ≤ (transpose L).det⁻¹ * K.moment μ x x := by
  have he : Continuous (fun l : V →L[ℝ] ℝ => l x) := continuous_id.clm_apply continuous_const
  exact K.integral_pull_le μ L hL hd (fun l => l x * l x) (he.mul he) (fun _ => mul_self_nonneg _)

end Body

namespace InvariantForm

variable {K : Body V} (F : InvariantForm K)

theorem deriv_q {v : ℝ → V} {w : V} (hv : HasDerivAt v w 0) :
    HasDerivAt (fun t => F.q (v t)) (2 * F.B (v 0) w) 0 := by
  have h := (F.continuousB.hasFDerivAt.comp_hasDerivAt 0 hv).clm_apply hv
  change HasDerivAt (fun t => F.q (v t)) (F.B w (v 0) + F.B (v 0) w) 0 at h
  rwa [F.symm w (v 0),← two_mul] at h

end InvariantForm

namespace Body
variable (K : Body V)

theorem zero_strain (hc : IsCompact K.K) (L : ℝ → V →ₗ[ℝ] V) (x w : V)
    (hL : ∀ t z, z ∈ K.K → L t z ∈ K.K) (h₀ : L 0 = LinearMap.id)
    (hf : ∀ z, DifferentiableAt ℝ (fun t => L t z) 0)
    (hx : HasDerivAt (fun t => L t x) w 0) : (K.invariantForm hc).B x w = 0 := by
  letI : MeasurableSpace (V →L[ℝ] ℝ) := borel _
  letI : BorelSpace (V →L[ℝ] ℝ) := ⟨rfl⟩
  letI : ProperSpace (V →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  let m : Measure (V →L[ℝ] ℝ) := Measure.addHaar
  let F := K.invariantForm hc
  let d := fun t => (transpose (L t)).det
  have h₁ : d 0 = 1 := by simp only [d,h₀,transpose_id,LinearMap.det_id]
  have hd : DifferentiableAt ℝ d 0 := det_diff L hf
  have hpos : ∀ᶠ t in 𝓝 0, 0 < d t :=
    hd.continuousAt.eventually (lt_mem_nhds (by rw [h₁]; exact zero_lt_one))
  have hmin : IsLocalMin (fun t => (d t)⁻¹) 0 := by
    filter_upwards [hpos] with t ht
    rw [h₁,inv_one]
    exact K.volume_ratio m hc (L t) (hL t) ht
  have hi := (hd.inv (by rw [h₁]; exact one_ne_zero)).hasDerivAt
  rw [hmin.hasDerivAt_eq_zero hi] at hi
  have hmax : IsLocalMax (fun t => F.q (L t x) - (d t)⁻¹ * F.q x) 0 := by
    filter_upwards [hpos] with t ht
    rw [h₀,LinearMap.id_apply,h₁,inv_one,one_mul,sub_self]
    exact sub_nonpos.mpr (K.moment_bound m (L t) (hL t) ht x)
  have h := hmax.hasDerivAt_eq_zero ((F.deriv_q hx).sub (hi.mul_const (F.q x)))
  rw [h₀,LinearMap.id_apply,zero_mul,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem invariant_skew (hc : IsCompact K.K) :
    ∃ F : InvariantForm K, ∀ (L : ℝ → V →ₗ[ℝ] V) (x w : V),
      (∀ t z, z ∈ K.K → L t z ∈ K.K) → L 0 = LinearMap.id →
      (∀ z, DifferentiableAt ℝ (fun t => L t z) 0) →
      HasDerivAt (fun t => L t x) w 0 → F.B x w = 0 :=
  ⟨K.invariantForm hc, K.zero_strain hc⟩

end Body
end Distinctions.Memory
