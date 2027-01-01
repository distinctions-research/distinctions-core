module

public import Distinctions.Memory.BranchSelector
public import Distinctions.Memory.MetricSkew

@[expose] public section

/-!
# A single local circuit with the answer velocity

Write V for a variable gate and C for the calibrated reader.
Prepare the input with the blank and run C. On the first output,
use a fresh pointer r to run V C⁻¹ and discard its second port.
Keep the untouched original second output. Apply V⁻¹ to this pair
and keep the first port. The circuit is the identity at V = C.

Only the action on products is specified. Their span gives the
derivative on arbitrary joint states, including correlated ones.
-/
noncomputable section
namespace Distinctions.Memory
open Branch
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] {K : Body V} {H : Body J} {D : Pair K H}

/-- Access to the reduced experiment on the first wire of a pair.
The second wire is a spectator. The product span is local tomography
in linear coordinates. -/
structure Wiring (D : Pair K H) (P : Gate H → Prop) where
  spans : Submodule.span ℝ {z | ∃ x y : V, z = D.prod x y} = ⊤
  use : Gate H → Gate H → V → J →ₗ[ℝ] J
  legal : ∀ C W r, P C → P W → r ∈ K.K → ∀ z ∈ H.K, use C W r z ∈ H.K
  product : ∀ C W r x y, use C W r (D.prod x y) =
    D.prod (D.left (W.U (C.U.symm (D.prod x r)))) y

namespace Reader
variable {P : Gate H → Prop} (R : Reader D) (L : Wiring D P)

def circuit (W : Gate H) : V →ₗ[ℝ] V :=
  D.left ∘ₗ W.U.symm.toLinearMap ∘ₗ L.use R.gate W R.r ∘ₗ R.run

theorem circuit_mem {W : Gate H} (hc : P R.gate) (hw : P W) (x : V) (hx : x ∈ K.K) :
    R.circuit L W x ∈ K.K :=
  D.left_mem (W.back (L.legal _ _ _ hc hw R.yes.1 _ (R.run_mem hx)))

theorem left_all {r : V} (hr : r ∈ K.K) (x : V) : D.left (D.prod x r) = x := by
  have h : D.left ∘ₗ D.prod.flip r = LinearMap.id :=
    LinearMap.ext_on K.spans fun _ hz => D.fst hz hr
  exact LinearMap.congr_fun h x

theorem circuit_self : R.circuit L R.gate = LinearMap.id := by
  have h : L.use R.gate R.gate R.r = LinearMap.id := by
    apply LinearMap.ext_on L.spans
    rintro _ ⟨x,y,rfl⟩
    rw [L.product, R.gate.U.apply_symm_apply,left_all R.yes.1]
    rfl
  ext x
  simp only [circuit,run,h,LinearMap.comp_apply,LinearMap.id_apply,
    LinearEquiv.coe_coe,LinearMap.flip_apply,LinearEquiv.symm_apply_apply]
  exact left_all R.ready.1 _

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {C : ℝ → Gate H} {B F : Op J}

theorem wire_diff (hf : HasDerivAt (moving C) F 0) (z : J) :
    DifferentiableAt ℝ (fun t => L.use R.gate (C t) R.r z) 0 := by
  have hz : z ∈ Submodule.span ℝ {q | ∃ x y : V, q = D.prod x y} := by
    rw [L.spans]; trivial
  induction hz using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,y,rfl⟩ := hu
    simp only [L.product]
    have h := hf.clm_apply (hasDerivAt_const (0:ℝ) (R.gate.U.symm (D.prod x R.r)))
    exact (map_deriv (D.prod.flip y) (map_deriv D.left h)).differentiableAt
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul r _ _ hx => simpa only [map_smul] using hx.const_smul r

theorem circuit_diff (hf : HasDerivAt (moving C) F 0) (hb : HasDerivAt (undo C) B 0)
    (x : V) : DifferentiableAt ℝ (fun t => R.circuit L (C t) x) 0 :=
  (map_deriv D.left (hb.clm_apply (R.wire_diff L hf (R.run x)).hasDerivAt)).differentiableAt

theorem circuit_deriv {x : V} (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0) (hb : HasDerivAt (undo C) B 0) :
    HasDerivAt (fun t => R.circuit L (C t) x) (R.velocity x B F) 0 := by
  have he : R.gate.U.symm (D.prod (D.left (R.run x)) R.r) = D.prod x R.blank := by
    rw [← R.yes_product hx hr]
    exact R.gate.U.symm_apply_apply _
  have hs (t : ℝ) : L.use R.gate (C t) R.r (R.run x) =
      D.prod (D.left ((C t).U (D.prod x R.blank))) R.r := by
    conv_lhs => rw [R.yes_product hx hr]
    rw [L.product,he]
  have h := hf.clm_apply (hasDerivAt_const (0:ℝ) (D.prod x R.blank))
  have h' := map_deriv D.left (hb.clm_apply (map_deriv (D.prod.flip R.r) (map_deriv D.left h)))
  have hv : D.prod (D.left (R.gate.U (D.prod x R.blank))) R.r = R.run x :=
    (R.yes_product hx hr).symm
  simp only [circuit,LinearMap.comp_apply,hs,LinearEquiv.coe_coe]
  simpa only [velocity,undo,moving,LinearMap.flip_apply,LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe,h₀,map_zero,add_zero,zero_add,hv,add_comm] using h'

include L in
theorem velocity_skew (hc : IsCompact K.K) (hp : ∀ t, P (C t))
    {x : V} (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0) (hb : HasDerivAt (undo C) B 0) :
    (K.invariantForm hc).B x (R.velocity x B F) = 0 :=
  K.zero_strain hc (fun t => R.circuit L (C t)) x _
    (fun t => R.circuit_mem L (h₀ ▸ hp 0) (hp t)) (by simpa [h₀] using R.circuit_self L)
    (R.circuit_diff L hf hb) (R.circuit_deriv L hx hr h₀ hf hb)

end Reader

theorem Body.separates [FiniteDimensional ℝ V] (hc : IsCompact K.K) (he : K.K.Nonempty) :
    Separates K := by
  intro w hw
  have hu := hw K.u (fun x hx => (K.normed hx).symm ▸ zero_le_one)
  let F := K.invariantForm hc
  obtain ⟨m,_,hm⟩ := hc.exists_isMinOn he (F.B w).continuous_of_finiteDimensional.continuousOn
  have h := hw (F.B w - F.B w m • K.u) (fun z hz => by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,K.normed hz,smul_eq_mul,mul_one]
    exact sub_nonneg.mpr (hm hz))
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,hu,smul_zero,sub_zero] at h
  by_contra hn
  exact (F.pos w hn).ne' h

end Distinctions.Memory
