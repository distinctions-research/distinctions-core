module

public import Limit

@[expose] public section

/-!
# Passing from near-critical improvements to a nontrivial tie

For a fixed odd size, a strict improvement can be found in every right
neighborhood of the critical exponent. If every such configuration has
spread bounded below, the bound survives at a tying configuration by
compactness. The entropy estimates enter only through the spread hypothesis.
-/

noncomputable section
open Filter Topology Set
namespace Distinctions

/-- Ordered sum of the squared sines of the doubled pair angles. -/
def spread (q : ℕ) (x y : Fin (2*q+1) → ℝ) : ℝ :=
  ∑ i, ∑ j, (1 - (2*(x i*x j + y i*y j)^2-1)^2)

theorem optimal_below_critical (q : ℕ) (_hq : 1 ≤ q) (p : ℝ) (hp : 0 < p)
    (hp' : p < critical q) : Optimal q p := by
  obtain ⟨b, hb, hpb⟩ := exists_lt_of_lt_csSup
    (show {r : ℝ | ∀ u : ℝ, 0 < u → u < r → Optimal q u}.Nonempty from
      ⟨0, fun _ hpos hneg => False.elim (not_lt_of_ge hpos.le hneg)⟩) hp'
  exact hb p hp hpb

theorem optimal_critical (q : ℕ) (_hq : 1 ≤ q) (hpos : 0 < critical q) :
    Optimal q (critical q) := by
  intro x y hu
  exact le_of_not_gt fun hb => (lt_irrefl _ (critical_lt_of_better hpos x y hu hb))

/-- A frame cheaper than the benchmark occurs arbitrarily close on the right. -/
theorem strict_winner_above (q : ℕ) (hq : 1 ≤ q) (hpos : 0 < critical q)
    (B : ℝ) (hB : critical q < B) :
    ∃ p : ℝ, critical q < p ∧ p < B ∧
      ∃ x y : Fin (2*q+1) → ℝ, (∀ i, (x i)^2+(y i)^2=1) ∧
        E q p x y < (q:ℝ)^2+(q+1:ℝ)^2 := by
  have hf : ¬ ∀ p : ℝ, 0 < p → p < B → Optimal q p := by
    intro he
    have hbdd : BddAbove {r : ℝ | ∀ u : ℝ, 0 < u → u < r → Optimal q u} := by
      refine ⟨2, fun b hb => le_of_not_gt fun hgt => ?_⟩
      exact two_not_optimal q hq (hb 2 (by norm_num) hgt)
    exact not_le_of_gt hB (le_csSup hbdd he)
  unfold Optimal at hf
  push Not at hf
  obtain ⟨p,hp,hpB,x,y,hu,hw⟩ := hf
  refine ⟨p,?_,hpB,x,y,hu,hw⟩
  apply lt_of_not_ge
  intro hle
  rcases hle.lt_or_eq with hlt|heq
  · exact not_le_of_gt hw (optimal_below_critical q hq p hp hlt x y hu)
  · subst p
    exact not_le_of_gt hw (optimal_critical q hq hpos x y hu)

private abbrev PlanarCoord (q : ℕ) := Fin (2*q+1) → ℝ
private abbrev State (q : ℕ) := ℝ × PlanarCoord q × PlanarCoord q

private theorem cx (q : ℕ) (i : Fin (2*q+1)) :
    Continuous (fun z : State q => z.2.1 i) :=
  (continuous_apply i).comp continuous_snd.fst

private theorem cy (q : ℕ) (i : Fin (2*q+1)) :
    Continuous (fun z : State q => z.2.2 i) :=
  (continuous_apply i).comp continuous_snd.snd

private theorem spread_cont (q : ℕ) :
    Continuous (fun z : State q => spread q z.2.1 z.2.2) := by
  unfold spread
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hdot := ((cx q i).mul (cx q j)).add ((cy q i).mul (cy q j))
  exact continuous_const.sub (((continuous_const.mul (hdot.pow 2)).sub continuous_const).pow 2)

private theorem energy_cont (q : ℕ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun z : State q => E q (max z.1 c) z.2.1 z.2.2) := by
  unfold E
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hdot := ((cx q i).mul (cx q j)).add ((cy q i).mul (cy q j))
  exact hdot.abs.rpow (continuous_fst.max continuous_const)
    (fun _ => Or.inr (lt_max_of_lt_right hc))

private theorem unit_bound {q : ℕ} (x y : PlanarCoord q)
    (hu : ∀ i, (x i)^2+(y i)^2=1) : x ∈ Icc (-1:PlanarCoord q) 1 := by
  have hv (i) : |x i| ≤ 1 :=
    abs_le_of_sq_le_sq (by linarith only [hu i,sq_nonneg (y i)]) zero_le_one
  exact ⟨fun i => (abs_le.mp (hv i)).1, fun i => (abs_le.mp (hv i)).2⟩

/-- The limit of strict improvements contains a nontrivial tie provided the
geometric estimate supplies a uniform spread gap on the given interval. -/
theorem compact_tie (q : ℕ) (hq : 1 ≤ q) (B : ℝ) (hB : critical q < B)
    (hpos : 0 < critical q) (_hB2 : B ≤ 2) (ε : ℝ) (_hε : 0 < ε)
    (haway : ∀ p : ℝ, critical q < p → p < B → ∀ x y : Fin (2*q+1) → ℝ,
      (∀ i, (x i)^2+(y i)^2=1) → E q p x y < (q:ℝ)^2+(q+1:ℝ)^2 → ε ≤ spread q x y) :
    ∃ x y : Fin (2*q+1) → ℝ, (∀ i, (x i)^2+(y i)^2=1) ∧
      E q (critical q) x y = (q:ℝ)^2+(q+1:ℝ)^2 ∧ ε ≤ spread q x y := by
  let box := Icc (-1:PlanarCoord q) 1
  let D : Set (State q) := (Icc (critical q) B) ×ˢ (box ×ˢ box)
  let U : Set (State q) := {z | ∀ i, (z.2.1 i)^2 + (z.2.2 i)^2 = 1}
  let S : Set (State q) := {z | ε ≤ spread q z.2.1 z.2.2}
  let W : Set (State q) :=
    {z | E q (max z.1 (critical q)) z.2.1 z.2.2 ≤ (q:ℝ)^2 + (q+1:ℝ)^2}
  have hc : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hu : IsClosed U := by
    unfold U
    rw [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_eq (((cx q i).pow 2).add ((cy q i).pow 2)) continuous_const
  have hs : IsClosed S := isClosed_le continuous_const (spread_cont q)
  have hw : IsClosed W := isClosed_le (energy_cont q hpos) continuous_const
  have hproj : IsClosed (Prod.fst '' (D ∩ U ∩ S ∩ W)) :=
    ((((hc.inter_right hu).inter_right hs).inter_right hw).image continuous_fst).isClosed
  have hmem : critical q ∈ Prod.fst '' (D ∩ U ∩ S ∩ W) := by
    apply hproj.closure_subset
    rw [mem_closure_iff_nhds]
    intro o ho
    obtain ⟨l,b,⟨hl,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
    obtain ⟨p,hp,hpm,x,y,hunit,hwin⟩ := strict_winner_above q hq hpos _ (lt_min hb hB)
    obtain ⟨hpb,hpB⟩ := lt_min_iff.mp hpm
    refine ⟨p, hsub ⟨hl.trans hp,hpb⟩, ⟨p,x,y⟩, ⟨⟨⟨?_,hunit⟩,?_⟩,?_⟩, rfl⟩
    · exact ⟨⟨hp.le,hpB.le⟩, unit_bound x y hunit,
        unit_bound y x (fun i => by rw [add_comm, hunit i])⟩
    · exact haway p hp hpB x y hunit hwin
    · change E q (max p (critical q)) x y ≤ _
      rw [max_eq_left hp.le]
      exact hwin.le
  obtain ⟨⟨p,x,y⟩,⟨⟨⟨_,hunit⟩,hspread⟩,hwin⟩,heq⟩ := hmem
  change p = critical q at heq
  subst p
  change E q (max (critical q) (critical q)) x y ≤ _ at hwin
  rw [max_self] at hwin
  exact ⟨x,y,hunit, le_antisymm hwin (optimal_critical q hq hpos x y hunit), hspread⟩

end Distinctions
