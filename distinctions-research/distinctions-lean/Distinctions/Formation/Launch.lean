module

public import Distinctions.Formation.Barriers
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Comparing the critical orbit to the two barriers

A conditional bound on the initial alignment of any increasing branch
that converges to the saddle. Existence of this branch and its
identification as the basin boundary are dynamical inputs.
-/

noncomputable section
namespace Distinctions.Formation.Barrier

open Set Filter Topology

/-- A continuous function ending positive must start positive if its
derivative at every zero before the endpoint is strictly negative. -/
private theorem comparison {f : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hc : ContinuousOn f (Icc 0 e)) (hend : 0 < f e)
    (hd : ∀ x ∈ Ico 0 e, ∃ d, HasDerivAt f d x ∧ (f x = 0 → d < 0)) :
    0 < f 0 := by
  by_contra! h
  have hclosed : IsClosed ((f ⁻¹' Iic 0) ∩ Icc 0 e) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  suffices Icc 0 e ⊆ f ⁻¹' Iic 0 from (not_le.mpr hend) (this (a := e) ⟨he, le_rfl⟩)
  refine hclosed.Icc_subset_of_forall_mem_nhdsWithin h ?_
  rintro x ⟨hx, hxe⟩
  obtain ⟨d, hdiff, hneg⟩ := hd x hxe
  change f x ≤ 0 at hx
  rcases hx.eq_or_lt with hz | hn
  · have hn' := neg_pos.mpr (hneg hz)
    have ht := (hasDerivAt_iff_tendsto.mp hdiff).eventually_lt_const hn'
    refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds ht) self_mem_nhdsWithin) ?_
    rintro y ⟨hy, hxy⟩
    change x < y at hxy
    change f y ≤ 0
    have hp := sub_pos.mpr hxy
    change ‖y - x‖⁻¹ * ‖f y - f x - (y - x) • d‖ < -d at hy
    simp only [Real.norm_eq_abs, abs_of_pos hp, smul_eq_mul, hz, sub_zero] at hy
    have hl := (le_abs_self _).trans_lt ((inv_mul_lt_iff₀ hp).mp hy)
    linarith
  · have ht := hdiff.continuousAt.eventually (gt_mem_nhds hn)
    exact mem_nhdsWithin_of_mem_nhds (ht.mono fun _ hy => le_of_lt hy)

private theorem curve_diff (b : Poly) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (w b) (deriv (w b) x) x :=
  ((ev_diff b x).div (ev_diff den x) (show ev den x ≠ 0 from (ev_pos (by decide) hx).ne')).differentiableAt.hasDerivAt

private theorem curve_cont (b : Poly) (e : ℝ) : ContinuousOn (w b) (Icc 0 e) :=
  fun _ hx => (curve_diff b hx.1).continuousAt.continuousWithinAt

/-- The branch is written as a graph over p(x). Its endpoint is the
large-p saddle. Tangency is imposed only before the endpoint. -/
structure CriticalCurve (g : ℝ → ℝ) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  continuous : ContinuousOn g (Icc 0 e)
  saddle : 1/2 < p e ∧ g e = 11/20 ∧ first (p e) (g e) = 0
  ceiling : ∀ x ∈ Icc 0 e, g x ≤ 11/20
  increasing : ∀ x ∈ Ico 0 e, 0 < first (p x) (g x)
  tangent : ∀ x ∈ Ico 0 e, HasDerivAt g (deriv g x) x ∧
    deriv g x * first (p x) (g x) = deriv p x * second (p x) (g x)

variable {g : ℝ → ℝ} {e : ℝ}

private theorem p_formula (x : ℝ) :
    p x = 636083 * x / (1000000 + 1000000 * x) := by
  norm_num [p, ratio, pNum, pDen, ev, mul_comm]

private theorem p_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : p x ≤ p y := by
  rw [p_formula, p_formula, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

private theorem upper_before_saddle (h : CriticalCurve g e) : 10^6 < e := by
  by_contra! he
  have hmono := p_mono h.nonneg he
  obtain ⟨he1, he2, he3⟩ := h.saddle
  rw [he2, first] at he3
  have hp := survival_endpoint.2.1
  have hprod := mul_nonneg (sub_nonneg.mpr hmono)
    (show 0 ≤ p (10^6) + p e - 1 by linarith)
  apply (not_le.mpr hp)
  calc
    _ ≤ (108/25) * p e * (1 - p e) := by
      apply sub_nonneg.mp
      rw [show (108/25) * p e * (1 - p e) - (108/25) * p (10^6) * (1 - p (10^6)) =
          (108/25) * ((p (10^6) - p e) * (p (10^6) + p e - 1)) by ring]
      exact mul_nonneg (by norm_num) hprod
    _ = 1 := by linarith only [he3]

private theorem slope_at_contact (h : CriticalCurve g e) (b : Poly)
    {x : ℝ} (hx : x ∈ Ico 0 e) (heq : g x = w b x) :
    (deriv g x - deriv (w b) x) * first (p x) (g x) = orientation b x := by
  rw [sub_mul, (h.tangent x hx).2, heq, orientation]

theorem lower_launch (h : CriticalCurve g e) : w lower 0 < g 0 := by
  have hend : 0 < g e - w lower e := by
    have hs := (barrier_signs h.nonneg).2.1
    obtain ⟨he1, _, he3⟩ := h.saddle
    have hlt : p e < 1 := by
      rw [p_formula, div_lt_iff₀ (by linarith [h.nonneg])]
      linarith [h.nonneg]
    by_contra! hn
    have hm := mul_nonpos_of_nonpos_of_nonneg hn
      (mul_pos (show 0 < p e by linarith) (sub_pos.mpr hlt)).le
    unfold first at hs he3
    linarith
  apply sub_pos.mp
  apply comparison h.nonneg (h.continuous.sub (curve_cont lower e)) hend
  intro x hx
  refine ⟨_, (h.tangent x hx).1.sub (curve_diff lower hx.1), ?_⟩
  intro hz
  have ht := slope_at_contact h lower hx (sub_eq_zero.mp hz)
  exact neg_of_mul_neg_left (ht.trans_lt (barrier_signs hx.1).1) (h.increasing x hx).le

theorem upper_launch (h : CriticalCurve g e) : g 0 < w upper 0 := by
  have he := upper_before_saddle h
  have hz : (0 : ℝ) ≤ 10^6 := by norm_num
  have hend := sub_pos.mpr ((h.ceiling _ ⟨hz, he.le⟩).trans_lt survival_endpoint.2.2)
  apply sub_pos.mp
  refine comparison hz ((curve_cont upper _).sub
    (h.continuous.mono (Icc_subset_Icc_right he.le))) hend ?_
  intro x hx
  have hxe : x ∈ Ico 0 e := ⟨hx.1, hx.2.trans he⟩
  refine ⟨_, (curve_diff upper hx.1).sub (h.tangent x hxe).1, ?_⟩
  intro hzero
  have ht := slope_at_contact h upper hxe (sub_eq_zero.mp hzero).symm
  rw [← neg_sub, neg_neg_iff_pos]
  exact pos_of_mul_pos_left (ht.symm ▸ (barrier_signs hx.1).2.2) (h.increasing x hxe).le

/-- The launch alignment is the nonnegative square root of initial w. -/
theorem launch_bracket (h : CriticalCurve g e) {z : ℝ} (hz : 0 ≤ z) (hinit : g 0 = z ^ 2) :
    26039 / 100000 < z ∧ z < 26046 / 100000 := by
  have hl := launches.1.trans (lower_launch h)
  have hu := (upper_launch h).trans launches.2
  rw [hinit] at hl hu
  constructor <;> nlinarith

end Distinctions.Formation.Barrier
