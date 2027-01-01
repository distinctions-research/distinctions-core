module

public import Distinctions.Memory.Geometry

@[expose] public section

/-!
# A residual trace forces a non-product output

What a Memory Must Do §12. Use the reader's own retained branch.
At an equatorial antipodal pair the two click probabilities are 1/2,
so replacing each joint output by the product of its marginals changes
the sum of retained outputs by half the residual contrast. At least one
of the two discrepancies is therefore at least a quarter of the contrast.
-/

noncomputable section
namespace Distinctions.Memory.Reader
open Module
open scoped RealInnerProductSpace
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

private theorem perpendicular (hd : 2 ≤ finrank ℝ K.Dir) (x : K.Coords) :
    ∃ z : K.Coords, ‖z‖ = 1 ∧ ⟪x,z⟫ = 0 := by
  let L := (innerSL ℝ x).toLinearMap
  have hdim : finrank ℝ ℝ < finrank ℝ K.Coords := by
    rw [finrank_self,finrank_euclideanSpace_fin]
    exact hd
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hdim
  rw [Ne,LinearMap.ker_eq_bot'] at hk
  push_neg at hk
  obtain ⟨w,hw,hne⟩ := hk
  have hp := norm_pos_iff.mpr hne
  refine ⟨‖w‖⁻¹ • w,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · change ⟪x,w⟫ = 0 at hw
    rw [real_inner_smul_right,hw,mul_zero]

variable (R : Reader D) (Q : BallChart K) {x y : V}

/-- The discrepancy is measured on the retained data by the same
instrument that produced the registration. -/
def traceGap (v : V) :=
  R.retain (R.run v - D.prod (D.left (R.run v)) (D.right (R.run v)))

theorem half_gap {v : V} (hv : v ∈ K.K) (he : R.effect v = 1/2) :
    R.traceGap v = R.branch v - (1/2:ℝ) • D.left (R.run v) := by
  have ht : R.test (D.right (R.run v)) = 1/2 := he
  rw [traceGap,map_sub,R.on_product _ (D.left_mem (R.run_mem hv)) _
    (D.right_mem (R.run_mem hv)),ht]
  rfl

private theorem antipodes (z : K.Coords) :
    Q.state z + Q.state (-z) = Q.center + Q.center := by
  rw [Q.neg_state]
  change Q.center + (Q.axis z : V) + (Q.center - (Q.axis z : V)) = _
  abel

theorem equator_sum (hd : 2 ≤ finrank ℝ K.Dir)
    (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : R.pointer x = R.r) (h₀ : R.pointer y = R.s) :
    ∃ z : K.Coords, ‖z‖ = 1 ∧ R.effect (Q.state z) = 1/2 ∧ R.effect (Q.state (-z)) = 1/2 ∧
      R.traceGap (Q.state z) + R.traceGap (Q.state (-z)) =
      (1/2:ℝ) • (D.left (R.run x) - D.left (R.run y)) := by
  obtain ⟨u,hu,_⟩ := Q.represents (K.normed hx)
  obtain ⟨v,hv,_⟩ := Q.represents (K.normed hy)
  subst x y
  have hp (w : V) (hw : w ∈ K.K) : R.effect w ∈ Set.Icc (0:ℝ) 1 :=
    R.probability _ (D.right_mem (R.run_mem hw))
  obtain ⟨_,hv,hform⟩ := Q.sharp R.effect hp ((Q.ball u).mp hx) ((Q.ball v).mp hy)
    ((congrArg R.test h₁).trans R.hit) ((congrArg R.test h₀).trans R.miss)
  subst v
  obtain ⟨z,hz,horth⟩ := perpendicular hd u
  have hp₁ : R.effect (Q.state z) = 1/2 := by rw [hform,horth,add_zero]
  have hp₀ : R.effect (Q.state (-z)) = 1/2 := by
    rw [hform,inner_neg_right,horth,neg_zero,add_zero]
  have hh := (antipodes Q z).trans (antipodes Q u).symm
  refine ⟨z,hz,hp₁,hp₀,?_⟩
  rw [R.half_gap (v:=Q.state z) ((Q.ball _).mpr hz.le) hp₁,
    R.half_gap (v:=Q.state (-z)) ((Q.ball _).mpr ((norm_neg z).le.trans hz.le)) hp₀,sub_add_sub_comm,
    ← map_add,← smul_add,← map_add,← map_add,hh,map_add,R.yes_branch hx h₁,
    R.no_branch hy h₀,add_zero,map_add,map_add]
  module

theorem large_gap (hd : 2 ≤ finrank ℝ K.Dir)
    (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : R.pointer x = R.r) (h₀ : R.pointer y = R.s) :
    ∃ z : K.Coords, ‖z‖ = 1 ∧ R.effect (Q.state z) = 1/2 ∧
      ‖D.left (R.run x) - D.left (R.run y)‖ / 4 ≤ ‖R.traceGap (Q.state z)‖ := by
  obtain ⟨z,hz,hp,hn,hs⟩ := R.equator_sum Q hd hx hy h₁ h₀
  have he := norm_add_le (R.traceGap (Q.state z)) (R.traceGap (Q.state (-z)))
  rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at he
  rcases le_total ‖R.traceGap (Q.state z)‖ ‖R.traceGap (Q.state (-z))‖ with h|h
  · exact ⟨-z,(norm_neg z).trans hz,hn,by linarith only [he,h]⟩
  · exact ⟨z,hz,hp,by linarith only [he,h]⟩

/-- No locality or connectedness hypothesis on the reader itself. -/
theorem nonproduct (hd : 2 ≤ finrank ℝ K.Dir)
    (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : R.pointer x = R.r) (h₀ : R.pointer y = R.s)
    (htrace : D.left (R.run x) ≠ D.left (R.run y)) :
    ∃ z : K.Coords, ‖z‖ = 1 ∧ R.run (Q.state z) ≠
      D.prod (D.left (R.run (Q.state z))) (D.right (R.run (Q.state z))) := by
  obtain ⟨z,hz,_,hle⟩ := R.large_gap Q hd hx hy h₁ h₀
  refine ⟨z,hz,?_⟩
  intro he
  have hgap : R.traceGap (Q.state z) = 0 := by
    unfold traceGap
    rw [sub_eq_zero.mpr he,map_zero]
  rw [hgap,norm_zero] at hle
  exact not_le_of_gt (div_pos (norm_sub_pos_iff.mpr htrace) (by norm_num : (0:ℝ)<4)) hle

end Distinctions.Memory.Reader
