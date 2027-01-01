module

public import Distinctions.Memory.Trace

@[expose] public section

/-!
# Exact dependence created by registration

Both complementary branches have rank one. The retained data distinguish
the joint output from the product of its marginals by the Bernoulli
variance of the pointer times the residual contrast. This holds for all
preparations, independently of dimension or a choice of coordinates.
-/
noncomputable section
namespace Distinctions.Memory.Registration
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}
  (P : Registration D) {R : Reader D} (hR : P.access.available R) {x y : V}
  (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : R.pointer x = R.r) (h₀ : R.pointer y = R.s)

include P hR hx hy h₁ h₀

omit hR in
private theorem other_pure : K.Pure (D.left (R.run y)) := by
  have hny : ¬K.Full y := by
    intro hf
    have h := hf.constant R.pointer (fun _ hz => R.pointer_mem hz)
      (show K.Pure (R.pointer y) by rw [h₀]; exact R.no) hx
    rw [h₁,h₀] at h
    have hh := congrArg R.test h
    rw [R.hit,R.miss] at hh
    exact one_ne_zero hh
  have hpy := P.access.boundary_pure P.compact hy hny
  have hp : H.Pure (R.run y) := R.gate.pure (D.pure_product hpy R.ready)
  have hy' : R.run y = D.prod (D.left (R.run y)) R.s := by
    have h := D.factor (R.run_mem hy) (show K.Pure (D.right (R.run y)) by
      change K.Pure (R.pointer y)
      rw [h₀]
      exact R.no)
    exact h.trans (congrArg (D.prod _) h₀)
  refine ⟨D.left_mem hp.1,?_⟩
  intro a b p ha hb hpos hlt he
  have ht : mix p (D.prod a R.s) (D.prod b R.s) = R.run y :=
    (map_mix (D.prod.flip R.s) p a b).symm.trans
      ((congrArg (D.prod.flip R.s) he).trans hy'.symm)
  obtain ⟨ha',hb'⟩ := hp.2 (D.valid ha R.no.1) (D.valid hb R.no.1) hpos hlt ht
  exact ⟨(D.fst ha R.no.1).symm.trans (congrArg D.left ha'),
    (D.fst hb R.no.1).symm.trans (congrArg D.left hb')⟩

/-- The unselected branch has the complementary mass and a fixed output
direction. No availability of a separate reversed reader is required. -/
theorem other_branch {v : V} (hv : v ∈ K.K) :
    D.left (R.run v) - R.branch v = (1 - R.effect v) • D.left (R.run y) := by
  let L := (D.left - R.retain) ∘ₗ R.run
  have hmx : L x = 0 := sub_eq_zero.mpr (R.yes_branch hx h₁).symm
  have hmy : L y = D.left (R.run y) := by
    change D.left (R.run y) - R.branch y = _
    rw [R.no_branch hy h₀,sub_zero]
  have hm : L (mix (1/2) x y) = (1/2:ℝ) • D.left (R.run y) := by
    rw [map_mix,hmx,hmy,mix,smul_zero,zero_add,show (1:ℝ)-1/2 = 1/2 by norm_num]
  have hf := P.access.full_answers hR hx hy h₁ h₀
  have hpos (w : V) (hw : w ∈ K.K) : K.Positive (L w) :=
    P.residual R hR _ (R.run_mem hw)
  have hh := hf.rank_one hpos (P.other_pure hx hy h₁ h₀) (by norm_num) hm v
  have hu : K.u (L v) = 1 - R.effect v := by
    change K.u (D.left (R.run v) - R.retain (R.run v)) = _
    rw [map_sub,K.normed (D.left_mem (R.run_mem hv)),R.mass _ (R.run_mem hv)]
    rfl
  rw [hu] at hh
  exact hh

theorem trace_gap {v : V} (hv : v ∈ K.K) :
    R.traceGap v = (R.effect v * (1-R.effect v)) • (D.left (R.run x) - D.left (R.run y)) := by
  have hb := (P.access.reader_pure P.compact hR hx hy h₁ h₀).2.2.1 v
  rw [R.yes_branch hx h₁] at hb
  have hl := sub_eq_iff_eq_add.mp (P.other_branch hR hx hy h₁ h₀ hv)
  rw [Reader.traceGap,map_sub,R.on_product _ (D.left_mem (R.run_mem hv)) _
    (D.right_mem (R.run_mem hv))]
  change R.branch v - R.effect v • D.left (R.run v) = _
  rw [hl,hb]
  module

theorem trace_gap_norm {v : V} (hv : v ∈ K.K) :
    ‖R.traceGap v‖ = R.effect v * (1-R.effect v) * ‖D.left (R.run x) - D.left (R.run y)‖ := by
  have hp : R.effect v ∈ Set.Icc (0:ℝ) 1 := R.probability _ (D.right_mem (R.run_mem hv))
  rw [P.trace_gap hR hx hy h₁ h₀ hv,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))]

theorem balanced_gap {v : V} (hv : v ∈ K.K) (he : R.effect v = 1/2) :
    ‖R.traceGap v‖ = ‖D.left (R.run x) - D.left (R.run y)‖ / 4 := by
  rw [P.trace_gap_norm hR hx hy h₁ h₀ hv,he]
  ring

theorem uncertain_nonproduct {v : V} (hv : v ∈ K.K) (hp : 0 < R.effect v)
    (hq : R.effect v < 1) (htrace : D.left (R.run x) ≠ D.left (R.run y)) :
    R.run v ≠ D.prod (D.left (R.run v)) (D.right (R.run v)) := by
  intro he
  have hg : R.traceGap v = 0 := by
    unfold Reader.traceGap
    rw [sub_eq_zero.mpr he,map_zero]
  rw [P.trace_gap hR hx hy h₁ h₀ hv] at hg
  exact smul_ne_zero (mul_pos hp (sub_pos.mpr hq)).ne' (sub_ne_zero.mpr htrace) hg

end Distinctions.Memory.Registration
