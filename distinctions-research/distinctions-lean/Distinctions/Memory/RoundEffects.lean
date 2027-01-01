module

public import Distinctions.Memory.RoundEuclidean
public import Distinctions.Memory.Registration
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# Sharp tests in the recovered coordinates

The two extreme reports force a test's offset and linear functional.
Boundary coverage supplies each direction by an actual available
reader. No assumption that every positive functional is available is
used.
-/

noncomputable section
namespace Distinctions.Memory.BallChart
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Body V}

private theorem same_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n x : E} (hn : ‖n‖ ≤ 1) (hx : ‖x‖ ≤ 1) (he : ⟪n,x⟫ = 1) : n = x := by
  apply norm_sub_eq_zero_iff.mp
  have h := norm_sub_sq_real n x
  nlinarith only [h,he,norm_nonneg (n-x),norm_nonneg n,norm_nonneg x,hn,hx]

variable (P : BallChart K)

theorem neg_state (z : K.Coords) : P.state (-z) = P.center - (P.axis z : V) := by
  simp [state,Body.plane,sub_eq_add_neg]

/-- All calibrated binary tests are fixed by their yes state. -/
theorem sharp (e : V →ₗ[ℝ] ℝ) (hb : ∀ x ∈ K.K, e x ∈ Set.Icc (0:ℝ) 1)
    {x y : K.Coords} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h₁ : e (P.state x) = 1) (h₀ : e (P.state y) = 0) :
    ‖x‖ = 1 ∧ y = -x ∧ ∀ z, e (P.state z) = (1 + ⟪x,z⟫)/2 := by
  have hcenter : e P.center = 1/2 := by
    have h₁' : 0 ≤ e (P.state (-x)) :=
      (hb _ ((P.ball _).mpr ((norm_neg x).le.trans hx))).1
    have h₀' : e (P.state (-y)) ≤ 1 :=
      (hb _ ((P.ball _).mpr ((norm_neg y).le.trans hy))).2
    rw [neg_state,map_sub] at h₀' h₁'
    change e (P.center + (P.axis x : V)) = 1 at h₁
    change e (P.center + (P.axis y : V)) = 0 at h₀
    rw [map_add] at h₁ h₀
    linarith only [h₁,h₀,h₁',h₀']
  let L := (2:ℝ) • (e.comp (K.Dir.subtype.comp P.axis.toLinearMap))
  let n := (InnerProductSpace.toDual ℝ K.Coords).symm (LinearMap.toContinuousLinearMap L)
  have hform (z : K.Coords) : e (P.state z) = (1 + ⟪n,z⟫)/2 := by
    have hz : ⟪n,z⟫ = 2 * e (P.axis z) := InnerProductSpace.toDual_symm_apply
    change e (P.center + (P.axis z : V)) = _
    rw [map_add,hcenter,hz]
    ring
  have hn : ‖n‖ ≤ 1 := by
    by_cases h : n = 0
    · simp [h]
    have hpos := norm_pos_iff.mpr h
    have hz : ‖‖n‖⁻¹ • n‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
    have hv : e (P.state (‖n‖⁻¹ • n)) ≤ 1 := (hb _ ((P.ball _).mpr hz.le)).2
    rw [hform,real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
      inv_mul_cancel₀ hpos.ne',one_mul] at hv
    linarith only [hv]
  rw [hform] at h₁ h₀
  have hnx : ⟪n,x⟫ = 1 := by linarith only [h₁]
  have hny : ⟪n,-y⟫ = 1 := by rw [inner_neg_right]; linarith only [h₀]
  have hxy := (same_unit hn ((norm_neg y).le.trans hy) hny).symm.trans (same_unit hn hx hnx)
  have hnx' := same_unit hn hx hnx
  rw [hnx'] at hnx hform
  rw [real_inner_self_eq_norm_sq] at hnx
  exact ⟨by nlinarith only [hnx,norm_nonneg x],by rw [← hxy,neg_neg],hform⟩

variable {J : Type*} [AddCommGroup J] [Module ℝ J]
  {H : Body J} {D : Pair K H}

/-- Every unit vector has a calibrated yes reader, whose partner is
necessarily antipodal in this same chart. -/
theorem all_directions (A : Access D) (x : K.Coords) (hx : ‖x‖ = 1) :
    ∃ R : Reader D, A.available R ∧ A.binary R.effect ∧
      R.pointer (P.state x) = R.r ∧ R.pointer (P.state (-x)) = R.s ∧
      ∀ z, R.effect (P.state z) = (1 + ⟪x,z⟫)/2 := by
  obtain ⟨h,hn⟩ := (P.sphere x).mpr hx
  obtain ⟨R,hR,hyes,y,hy,hno⟩ := A.cover _ h hn
  obtain ⟨z,hz,_⟩ := P.represents (K.normed hy)
  subst y
  have hy' : ‖z‖ ≤ 1 := (P.ball z).mp hy
  have hp (v : V) (hv : v ∈ K.K) : R.effect v ∈ Set.Icc (0:ℝ) 1 :=
    R.probability _ (D.right_mem (R.run_mem hv))
  have he₁ : R.effect (P.state x) = 1 := (congrArg R.test hyes).trans R.hit
  have he₀ : R.effect (P.state z) = 0 := (congrArg R.test hno).trans R.miss
  obtain ⟨_,he,hs⟩ := P.sharp R.effect hp hx.le hy' he₁ he₀
  exact ⟨R,hR,A.can_read R hR,hyes,he ▸ hno,hs⟩

end Distinctions.Memory.BallChart
