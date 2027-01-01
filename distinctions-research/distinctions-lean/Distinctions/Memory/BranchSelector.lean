module

public import Distinctions.Memory.Branch
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# A two-pass alternative to the eigenbranch

Apply the restored filter twice to a fixed, full-support preparation,
then divide by the total remaining mass. At every calibrated reader
this extracts its answer. Differentiating the outer filter produces the
desired velocity. The derivative of the inner filter contributes only
in the answer direction, which normalization removes.
-/

noncomputable section
namespace Distinctions.Memory
open Filter Topology ContDiff Branch
variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

namespace Branch

/-- Differentiate the normalized output of two uses of the same filter.
Only the derivative at the distinguished eigenvector survives. -/
theorem two_pass (u e : V →L[ℝ] ℝ) (x : V) {a : V} (hu : u x = 1) (he : e x = 1)
    (ha : e a ≠ 0) {M : ℝ → Op V} {L : Op V}
    (hr : ∀ w, M 0 w = e w • x) (hd : HasDerivAt M L 0) (hm : u (L x) = 0) :
    HasDerivAt (fun t => (u (M t (M t a)))⁻¹ • M t (M t a)) (L x) 0 := by
  have h := hd.clm_apply (hd.clm_apply (hasDerivAt_const (0:ℝ) a))
  have h₀ : M 0 (M 0 a) = e a • x := by rw [hr a,map_smul,hr x,he,one_smul]
  simp only [map_zero,add_zero] at h
  have hmass := u.hasFDerivAt.comp_hasDerivAt 0 h
  have hne : u (M 0 (M 0 a)) ≠ 0 := by rw [h₀,map_smul,hu,smul_eq_mul,mul_one]; exact ha
  have ht := (hmass.inv hne).smul h
  convert ht using 1
  simp only [Function.comp_apply,h₀,hr,he,hu,hm,map_smul,map_add,smul_eq_mul,
    mul_one,mul_zero,zero_add,add_zero,smul_add,inv_smul_smul₀ ha,smul_smul]
  have hc : -e (L a) / e a ^ 2 * e a = -(e a)⁻¹ * e (L a) := by field_simp; ring
  rw [hc,neg_mul,neg_smul]
  abel

end Branch

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

namespace Reader
variable (R : Reader D)

/-- Ambient variables are the forward and backward matrices. They
need only be mutual inverses on the actual group. -/
def point (g : Gate H) : Op J × Op J :=
  (LinearMap.toContinuousLinearMap g.U.toLinearMap,
    LinearMap.toContinuousLinearMap g.U.symm.toLinearMap)

def matrix (z : Op J × Op J) : Op V :=
  (LinearMap.toContinuousLinearMap D.left).comp
    (z.2.comp ((LinearMap.toContinuousLinearMap (D.prod.flip R.r)).comp
      ((LinearMap.toContinuousLinearMap R.retain).comp
        (z.1.comp (LinearMap.toContinuousLinearMap (D.prod.flip R.blank))))))

theorem matrix_apply (g : Gate H) (a : V) : R.matrix (point g) a = R.filtered g a := rfl

theorem regular_matrix (z : Op J × Op J) : ContDiffAt ℝ ω R.matrix z :=
  contDiffAt_const.clm_comp (contDiffAt_snd.clm_comp (contDiffAt_const.clm_comp
    (contDiffAt_const.clm_comp (contDiffAt_fst.clm_comp contDiffAt_const))))

variable {C : ℝ → Gate H} {B F : Op J} {x a : V}

theorem matrix_deriv (hf : HasDerivAt (moving C) F 0) (hb : HasDerivAt (undo C) B 0) :
    ∃ L : Op V, HasDerivAt (fun t => R.matrix (point (C t))) L 0 := by
  have h := (hasDerivAt_const (0:ℝ) (LinearMap.toContinuousLinearMap D.left)).clm_comp
    (hb.clm_comp ((hasDerivAt_const (0:ℝ) (LinearMap.toContinuousLinearMap
      (D.prod.flip R.r))).clm_comp ((hasDerivAt_const (0:ℝ) (LinearMap.toContinuousLinearMap
        R.retain)).clm_comp (hf.clm_comp (hasDerivAt_const (0:ℝ)
          (LinearMap.toContinuousLinearMap (D.prod.flip R.blank)))))))
  exact ⟨_,h⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem full_effect_pos (hx : x ∈ K.K) (hr : R.pointer x = R.r) (ha : K.Full a) :
    0 < R.effect a := by
  obtain ⟨y,hy,p,hp,hq,hh⟩ := ha.2 x hx
  have h₀ : 0 ≤ R.effect y := (R.probability _ (D.right_mem (R.run_mem hy))).1
  have h₁ : R.effect x = 1 := by simp [effect,hr,R.hit]
  rw [← hh,map_mix,h₁,mix,smul_eq_mul,mul_one]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hq.le) h₀)

def selector (a : V) (g : Gate H) :=
  (K.u (R.filtered g (R.filtered g a)))⁻¹ • R.filtered g (R.filtered g a)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem twice (hr : R.pointer x = R.r) (hrank : ∀ w, R.restore w = R.effect w • x) (a : V) :
    R.filtered R.gate (R.filtered R.gate a) = R.effect a • x := by
  change R.restore (R.restore a) = _
  have h₁ : R.effect x = 1 := by simp [effect,hr,R.hit]
  rw [hrank a,map_smul,hrank x,h₁,one_smul]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ J] in
theorem selector_eq (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (hrank : ∀ w, R.restore w = R.effect w • x) (ha : R.effect a ≠ 0) :
    R.selector a R.gate = x := by
  rw [selector,R.twice hr hrank,map_smul,smul_eq_mul,K.normed hx,mul_one,inv_smul_smul₀ ha]

theorem selector_deriv (hs : Separates K) (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (h₀ : C 0 = R.gate) (hf : HasDerivAt (moving C) F 0) (hb : HasDerivAt (undo C) B 0)
    (hn : ∀ t, K.Positive ((D.left - R.retain) ((C t).U (D.prod x R.blank))))
    (hrank : ∀ w, R.restore w = R.effect w • x) (ha : R.effect a ≠ 0) :
    HasDerivAt (fun t => R.selector a (C t)) (R.velocity x B F) 0 := by
  obtain ⟨L,hL⟩ := R.matrix_deriv hf hb
  have hvel : L x = R.velocity x B F := by
    have v := hL.clm_apply (hasDerivAt_const (0:ℝ) x)
    have w := R.filtered_deriv hs hx hr h₀ hf hb hn (hasDerivAt_const (0:ℝ) x) rfl
    simp only [map_zero,add_zero] at v w
    exact v.unique w
  have he : R.effect x = 1 := by simp [effect,hr,R.hit]
  have hm : K.u (L x) = 0 := hvel ▸ R.mass_velocity hs hx hr h₀ hf hb hn
  rw [← hvel]
  exact two_pass (LinearMap.toContinuousLinearMap K.u) (LinearMap.toContinuousLinearMap R.effect)
    x (K.normed hx) he ha (fun w => by rw [h₀]; exact hrank w) hL hm


/-- The formula extends off the gate group to a rational map of the
two matrices. In particular the same extension works at every calibrated
reader with a given blank, pointer and retaining operation. -/
def ambient (a : V) (z : Op J × Op J) :=
  (K.u (R.matrix z (R.matrix z a)))⁻¹ • R.matrix z (R.matrix z a)

theorem ambient_gate (a : V) (g : Gate H) : R.ambient a (point g) = R.selector a g := rfl

theorem regular_ambient {z : Op J × Op J} (h : K.u (R.matrix z (R.matrix z a)) ≠ 0) :
    AnalyticAt ℝ (R.ambient a) z := by
  have hd := R.regular_matrix z
  have he := hd.clm_apply (hd.clm_apply (contDiffAt_const (c:=a)))
  let u := LinearMap.toContinuousLinearMap K.u
  exact (((u.contDiff.contDiffAt.comp z he).inv h).smul he).analyticAt

theorem analytic_selector (hx : x ∈ K.K) (hr : R.pointer x = R.r)
    (hrank : ∀ w, R.restore w = R.effect w • x) (ha : R.effect a ≠ 0) :
    AnalyticAt ℝ (R.ambient a) (point R.gate) := by
  apply R.regular_ambient
  rw [matrix_apply,matrix_apply,R.twice hr hrank,map_smul,smul_eq_mul,K.normed hx,mul_one]
  exact ha

end Reader
end Distinctions.Memory
