module

public import Distinctions.Memory.ExactTrace

@[expose] public section

/-!
# Local leakage of a calibrated memory

On the recovered sphere, the probability of the opposite answer is
one quarter of the squared chord length. The first derivative of a
boundary path therefore determines its second-order leakage. No
second derivative of the path or the control is required.
-/

noncomputable section
namespace Distinctions.Memory
open Filter Topology
open scoped RealInnerProductSpace
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V]
  {K : Body V} {H : Body J} {D : Pair K H}

namespace BallChart
variable (Q : BallChart K)

/-- Project off the mass component, then use Euclidean coordinates. -/
def coords : V →L[ℝ] K.Coords :=
  (Q.axis.symm.toLinearMap.comp
    ((LinearMap.id - K.u.smulRight Q.center).codRestrict K.Dir (by
      intro x
      change K.u (x - K.u x • Q.center) = 0
      rw [map_sub,map_smul,smul_eq_mul,K.normed Q.full.1,mul_one,sub_self]))).toContinuousLinearMap

theorem coords_apply (x : V) :
    (Q.axis (Q.coords x) : V) = x - K.u x • Q.center := by
  let d : K.Dir := ⟨x - K.u x • Q.center,LinearMap.mem_ker.mpr (by
    rw [map_sub,map_smul,smul_eq_mul,K.normed Q.full.1,mul_one,sub_self])⟩
  exact congrArg Subtype.val (Q.axis.apply_symm_apply d)

theorem state_coords {x : V} (hx : x ∈ K.K) : Q.state (Q.coords x) = x := by
  change Q.center + (Q.axis (Q.coords x) : V) = x
  rw [Q.coords_apply,K.normed hx,one_smul,add_sub_cancel]

end BallChart

namespace Reader
variable (R : Reader D) (Q : BallChart K) {x y w : V} {c : ℝ → V}
  (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : R.pointer x = R.r) (h₀ : R.pointer y = R.s)
include hx hy h₁ h₀

theorem chord_leakage {z : V} (hz : z ∈ K.K ∧ ¬ K.Full z) :
    1 - R.effect z = ‖Q.coords z - Q.coords x‖^2 / 4 := by
  have hp (v : V) (hv : v ∈ K.K) : R.effect v ∈ Set.Icc (0:ℝ) 1 :=
    R.probability _ (D.right_mem (R.run_mem hv))
  have hmem {v : V} (hv : v ∈ K.K) : ‖Q.coords v‖ ≤ 1 := by
    apply (Q.ball _).mp
    change Q.state (Q.coords v) ∈ K.K
    rwa [Q.state_coords hv]
  obtain ⟨hn,_,hf⟩ := Q.sharp R.effect hp (hmem hx) (hmem hy)
    (by rw [Q.state_coords hx]; exact (congrArg R.test h₁).trans R.hit)
    (by rw [Q.state_coords hy]; exact (congrArg R.test h₀).trans R.miss)
  have hz' : ‖Q.coords z‖ = 1 := by
    apply (Q.sphere _).mp
    change Q.state (Q.coords z) ∈ K.K ∧ ¬K.Full (Q.state (Q.coords z))
    rwa [Q.state_coords hz.1]
  have he := hf (Q.coords z)
  rw [Q.state_coords hz.1] at he
  rw [he,norm_sub_rev,norm_sub_sq_real,hn,hz']
  ring

variable (hc : c 0 = x) (hd : HasDerivAt c w 0) (hs : ∀ t, c t ∈ K.K ∧ ¬ K.Full (c t))
include hc hd hs

theorem leakage_limit :
    Tendsto (fun t : ℝ => (1 - R.effect (c t)) / t^2) (𝓝[≠] 0) (𝓝 (‖Q.coords w‖^2 / 4)) := by
  have ht := Q.coords.hasFDerivAt.comp_hasDerivAt 0 hd
  apply ((ht.tendsto_slope_zero.norm.pow 2).div_const 4).congr'
  filter_upwards with t
  simp only [zero_add,Function.comp_apply,hc,R.chord_leakage Q hx hy h₁ h₀ (hs t),
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow]
  ring

include Q in
omit hs in
theorem quadratic_leakage (hw : w ≠ 0) (hs : ∀ t, c t ∈ K.K ∧ ¬ K.Full (c t)) :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun t : ℝ => (1 - R.effect (c t)) / t^2) (𝓝[≠] 0) (𝓝 κ) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < R.effect (c t) ∧ R.effect (c t) < 1 := by
  have hu : K.u w = 0 := by
    have h : HasDerivAt (fun t => K.u (c t)) (K.u w) 0 :=
      K.u.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
    simp only [K.normed (hs _).1] at h
    exact h.unique (hasDerivAt_const _ _)
  have hn : Q.coords w ≠ 0 := by
    intro h
    have hh := Q.coords_apply w
    rw [hu,zero_smul,sub_zero,h,map_zero,Submodule.coe_zero] at hh
    exact hw hh.symm
  have hpos : 0 < ‖Q.coords w‖^2 / 4 := by positivity
  have ht := R.leakage_limit Q hx hy h₁ h₀ hc hd hs
  refine ⟨_,hpos,ht,?_⟩
  have he : Tendsto (fun t => R.effect (c t)) (𝓝[≠] 0) (𝓝 1) := by
    have h := (R.effect.continuous_of_finiteDimensional.continuousAt.comp hd.continuousAt).tendsto
    have he' : R.effect x = 1 := (congrArg R.test h₁).trans R.hit
    simp only [Function.comp_apply,hc,he'] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [he.eventually_const_lt zero_lt_one,ht.eventually_const_lt hpos,
    eventually_mem_nhdsWithin] with t h₁' h₂' ht'
  have hn' : t ≠ 0 := ht'
  exact ⟨h₁',sub_pos.mp ((div_pos_iff_of_pos_right (sq_pos_of_ne_zero hn')).mp h₂')⟩

end Reader
end Distinctions.Memory
