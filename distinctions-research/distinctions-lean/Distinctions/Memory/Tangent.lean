module

public import Distinctions.Memory.Purity
public import Distinctions.Memory.Gauge
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! # Tangent calculation for a calibrated reader (§§10–11)

Only the gate at time zero has to be a reader. We differentiate the actual
reset-and-invert experiment. The local orbit and covering arguments are
separate from this calculation.
-/

noncomputable section
namespace Distinctions.Memory

open Filter Topology
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ J] {K : Body V} {H : Body J} {D : Pair K H}

omit [FiniteDimensional ℝ J] in
theorem map_deriv (L : V →ₗ[ℝ] J) {v : ℝ → V} {w : V} (h : HasDerivAt v w 0) :
    HasDerivAt (fun t => L (v t)) (L w) 0 := by
  simpa using (hasDerivAt_const (0:ℝ) (LinearMap.toContinuousLinearMap L)).clm_apply h

/-- An operationally separating family of nonnegative tests. -/
def Separates (K : Body V) := ∀ w, (∀ e : V →ₗ[ℝ] ℝ, (∀ z ∈ K.K, 0 ≤ e z) → e w = 0) → w = 0

theorem zero_velocity (hs : Separates K) {v : ℝ → V} {w : V}
    (hv : HasDerivAt v w 0) (h₀ : v 0 = 0) (hn : ∀ t, K.Positive (v t)) : w = 0 := by
  apply hs
  intro e he
  have hm : IsLocalMin (fun t => e (v t)) 0 := by
    apply Eventually.of_forall
    intro t
    obtain ⟨r,hr,x,hx,h⟩ := hn t
    simp only [h₀,map_zero,h,map_smul,smul_eq_mul]
    exact mul_nonneg hr (he x hx)
  exact hm.hasDerivAt_eq_zero (map_deriv e hv)

namespace Reader

variable (R : Reader D)

/-- Prepare, run the varying gate, keep one report, reattach its pure
pointer, run backwards and discard the second memory. -/
def filtered (C : Gate H) (x : V) :=
  D.left (C.U.symm (D.prod (R.retain (C.U (D.prod x R.blank))) R.r))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem filtered_mass (C : Gate H) {x : V} (hx : x ∈ K.K) :
    K.u (R.filtered C x) ≤ 1 := by
  let S := D.left ∘ₗ C.U.symm.toLinearMap ∘ₗ D.prod.flip R.r
  have hs (y) (hy : y ∈ K.K) : S y ∈ K.K := D.left_mem (C.back (D.valid hy R.yes.1))
  let z := C.U (D.prod x R.blank)
  have hz : z ∈ H.K := C.fwd (D.valid hx R.ready.1)
  change K.u (S (R.retain z)) ≤ 1
  rw [Body.preserves S hs,R.mass z hz]
  exact (R.probability _ (D.right_mem hz)).2

def moving (C : ℝ → Gate H) (t : ℝ) :=
  LinearMap.toContinuousLinearMap (C t).U.toLinearMap

def undo (C : ℝ → Gate H) (t : ℝ) :=
  LinearMap.toContinuousLinearMap (C t).U.symm.toLinearMap

variable {x : V} {C : ℝ → Gate H} {B F : J →L[ℝ] J}

/-- The velocity of the rejected branch vanishes. -/
theorem retain_deriv (hs : Separates K) (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0)
    (hn : ∀ t, K.Positive ((D.left - R.retain) ((C t).U (D.prod x R.blank)))) :
    R.retain (F (D.prod x R.blank)) = D.left (F (D.prod x R.blank)) := by
  have he : (D.left-R.retain) ((C 0).U (D.prod x R.blank)) = 0 := by
    rw [h₀]
    exact sub_eq_zero.mpr (R.yes_branch hx hr).symm
  have hv : HasDerivAt (fun t => (C t).U (D.prod x R.blank)) (F (D.prod x R.blank)) 0 := by
    simpa [moving] using hf.clm_apply (hasDerivAt_const (0 : ℝ) (D.prod x R.blank))
  exact (sub_eq_zero.mp (zero_velocity hs (map_deriv (D.left-R.retain) hv) he hn)).symm

def velocity (x : V) (B F : J →L[ℝ] J) :=
  D.left (R.gate.U.symm (D.prod (D.left (F (D.prod x R.blank))) R.r) +
    B (R.run x))

theorem filtered_deriv (hs : Separates K) (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0) (hb : HasDerivAt (undo C) B 0)
    (hn : ∀ t, K.Positive ((D.left - R.retain) ((C t).U (D.prod x R.blank))))
    {v : ℝ → V} {w : V} (hv : HasDerivAt v w 0) (hv₀ : v 0 = x) :
    HasDerivAt (fun t => R.filtered (C t) (v t)) (R.velocity x B F + R.restore w) 0 := by
  have h₁ := hf.clm_apply (map_deriv (D.prod.flip R.blank) hv)
  have h₂ := map_deriv (D.prod.flip R.r) (map_deriv R.retain h₁)
  have h₃ := map_deriv D.left (hb.clm_apply h₂)
  have he := R.retain_deriv hs hx hr h₀ hf hn
  have hprod : D.prod (R.retain (R.gate.U (D.prod x R.blank))) R.r = R.run x := by
    change D.prod (R.branch x) R.r = _
    rw [R.yes_branch hx hr,← R.yes_product hx hr]
  have un (L : J →ₗ[ℝ] J) (z : J) : LinearMap.toContinuousLinearMap L z = L z := rfl
  simp only [hv₀,moving,undo,LinearMap.flip_apply,un,
    LinearEquiv.coe_coe,h₀, map_add, he, hprod] at h₃
  convert h₃ using 1
  simp only [velocity,restore,branch,run,map_add,LinearMap.comp_apply,
    LinearMap.flip_apply,LinearEquiv.coe_coe]
  abel


/-- The mass of the selected branch is maximal at the calibrated reader. -/
theorem mass_velocity (hs : Separates K) (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0) (hb : HasDerivAt (undo C) B 0)
    (hn : ∀ t, K.Positive ((D.left - R.retain) ((C t).U (D.prod x R.blank)))) :
    K.u (R.velocity x B F) = 0 := by
  have hv := R.filtered_deriv hs hx hr h₀ hf hb hn (hasDerivAt_const (0:ℝ) x) rfl
  rw [map_zero,add_zero] at hv
  have hm : IsLocalMax (fun t => K.u (R.filtered (C t) x)) 0 := by
    apply Eventually.of_forall
    intro t
    change K.u (R.filtered (C t) x) ≤ K.u (R.filtered (C 0) x)
    rw [h₀,show R.filtered R.gate x = x from R.restored hx hr,K.normed hx]
    exact R.filtered_mass _ hx
  exact hm.hasDerivAt_eq_zero (map_deriv K.u hv)

/-- The derivative of a normalized simple eigenbranch is fixed by the
gate motion. Differentiability of the branch is an explicit input. -/
theorem eigen_velocity (hs : Separates K) (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0) (hb : HasDerivAt (undo C) B 0)
    (hn : ∀ t, K.Positive ((D.left - R.retain) ((C t).U (D.prod x R.blank))))
    (hrank : ∀ w, R.restore w = R.effect w • x)
    {v : ℝ → V} {w : V} (hv : HasDerivAt v w 0) (hv₀ : v 0 = x)
    {μ : ℝ → ℝ} {a : ℝ} (hμ : HasDerivAt μ a 0) (hμ₀ : μ 0 = 1)
    (hnorm : ∀ᶠ t in 𝓝 0, K.u (v t) = 1)
    (he : ∀ᶠ t in 𝓝 0, R.filtered (C t) (v t) = μ t • v t) :
    w = R.velocity x B F := by
  have h1 := R.filtered_deriv hs hx hr h₀ hf hb hn hv hv₀
  have h2 := hμ.smul hv
  have hh := h1.unique (h2.congr_of_eventuallyEq he)
  rw [hv₀,hμ₀,one_smul,hrank] at hh
  have hw : K.u w = 0 :=
    (map_deriv K.u hv).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq hnorm)
  have ha := congrArg K.u hh
  simp only [map_add,map_smul,K.normed hx,smul_eq_mul,mul_one,hw,zero_add,
    R.mass_velocity hs hx hr h₀ hf hb hn] at ha
  rw [ha] at hh
  exact (add_right_cancel hh).symm

omit [FiniteDimensional ℝ V] in
/-- Eliminate the derivative of the inverse using the constant round trip. -/
theorem inverse_action (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0)
    (hb : HasDerivAt (undo C) B 0) (z : J) :
    B (R.gate.U z) = -(R.gate.U.symm (F z)) := by
  have hv := hb.clm_apply (hf.clm_apply (hasDerivAt_const (0:ℝ) z))
  have hu (t : ℝ) : undo C t (moving C t z) = z := (C t).U.symm_apply_apply z
  simp only [hu,map_zero,add_zero] at hv
  have hz := hv.unique (hasDerivAt_const (0:ℝ) z)
  unfold moving undo at hz
  rw [h₀] at hz
  exact eq_neg_of_add_eq_zero_left hz

omit [FiniteDimensional ℝ V] in
/-- Formula in terms of the joint and reduced velocities of the calibrated input. -/
theorem velocity_formula (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0)
    (hb : HasDerivAt (undo C) B 0) (x : V) :
    let q := F (D.prod x R.blank)
    R.velocity x B F = D.left (R.gate.U.symm (D.prod (D.left q) R.r - q)) := by
  change D.left (_ + B (R.gate.U (D.prod x R.blank))) = _
  rw [R.inverse_action h₀ hf hb,← sub_eq_add_neg,← map_sub]

end Reader
end Distinctions.Memory
