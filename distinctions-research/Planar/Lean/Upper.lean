module

public import Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Explicit configurations for the planar threshold

The energy here is ordered and includes the diagonal. Repeating the two
coordinate axes gives the proposed bound for every positive exponent.
An orthogonal basis repeated q-1 times plus an equilateral triple gives
a strict improvement of 1/2 at exponent 2, for every q ≥ 1.
-/

namespace Distinctions

theorem realize_configuration {ι : Type} [Fintype ι]
    (q : ℕ) (p a : ℝ) (u v : ι → ℝ)
    (hc : Fintype.card ι = 2 * q + 1)
    (hu : ∀ i, (u i)^2 + (v i)^2 = 1)
    (he : (∑ i, ∑ j, |u i * u j + v i * v j| ^ p) = a) :
    ∃ x y : Fin (2*q+1) → ℝ, (∀ i, (x i)^2 + (y i)^2 = 1) ∧ E q p x y = a := by
  let e : Fin (2*q+1) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hc])
  refine ⟨fun i => u (e i), fun i => v (e i), fun i => hu (e i), ?_⟩
  unfold E
  calc
    _ = ∑ i, ∑ j : ι, |u (e i) * u j + v (e i) * v j| ^ p := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j => |u (e i) * u j + v (e i) * v j| ^ p)
    _ = a := by
      rw [← he]
      exact e.sum_comp (fun i => ∑ j, |u i * u j + v i * v j| ^ p)

/-- The repeated-axis benchmark is attained by a unit configuration. -/
theorem repeated_attains (q : ℕ) (p : ℝ) (hp : 0 < p) :
    ∃ x y : Fin (2*q+1) → ℝ, (∀ i, (x i)^2 + (y i)^2 = 1) ∧
      E q p x y = (q:ℝ)^2 + (q+1:ℝ)^2 := by
  let u : Fin q ⊕ Fin (q+1) → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  let v : Fin q ⊕ Fin (q+1) → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  refine realize_configuration q p _ u v ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · intro i
    cases i <;> simp [u,v]
  · simp [u,v, Real.zero_rpow hp.ne', Real.one_rpow]
    ring

/-- A tight frame exists in the plane for every odd cardinality ≥ 3.
Take q copies of (1,0), q-1 copies of (0,1) and two tilted unit vectors. -/
theorem tight_attains_two (q : ℕ) (hq : 1 ≤ q) :
    ∃ x y : Fin (2*q+1) → ℝ, (∀ i, (x i)^2 + (y i)^2 = 1) ∧
      E q 2 x y = (2*(q:ℝ)+1)^2 / 2 := by
  let u : (Fin q ⊕ Fin (q-1)) ⊕ (Unit ⊕ Unit) → ℝ :=
    Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (fun _ => -(1/2))
  let v : (Fin q ⊕ Fin (q-1)) ⊕ (Unit ⊕ Unit) → ℝ :=
    Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1))
      (Sum.elim (fun _ => Real.sqrt 3 / 2) (fun _ => -(Real.sqrt 3 / 2)))
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have unit : ∀ i, (u i)^2 + (v i)^2 = 1 := by
    rintro ((i | i) | (i | i)) <;> norm_num [u, v, div_pow, hs]
  have tight (a b : ℝ) :
      (∑ j, |a * u j + b * v j| ^ (2:ℝ)) = (q + 1/2 : ℝ) * (a^2 + b^2) := by
    simp [u, v, Nat.cast_sub hq]
    linear_combination (b^2/2) * hs
  refine realize_configuration q 2 _ u v ?_ unit ?_
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  · simp_rw [tight, unit, mul_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
      Nat.cast_add, Nat.cast_sub hq, Nat.cast_one]
    ring

/-- At squared cost the repeated orthogonal pair loses by 1/2. -/
theorem two_not_optimal (q : ℕ) (hq : 1 ≤ q) : ¬ Optimal q 2 := by
  intro h
  obtain ⟨x, y, hu, he⟩ := tight_attains_two q hq
  have hle := h x y hu
  rw [he] at hle
  linarith

open Filter Topology

/-- For any fixed configuration its energy depends continuously on the
positive exponent, even when some inner products vanish. -/
theorem energy_continuousAt {q : ℕ} (x y : Fin (2*q+1) → ℝ) {p : ℝ} (hp : 0 < p) :
    ContinuousAt (fun z => E q z x y) p := by
  unfold ContinuousAt E
  refine tendsto_finsetSum _ (fun i _ => ?_)
  refine tendsto_finsetSum _ (fun j _ => ?_)
  exact Real.continuousAt_const_rpow' hp.ne'

/-- One strictly cheaper frame puts the critical exponent strictly below
the tested exponent, by continuity. -/
theorem critical_lt_of_better {q : ℕ} {p : ℝ} (hp : 0 < p)
    (x y : Fin (2*q+1) → ℝ) (hu : ∀ i, (x i)^2 + (y i)^2 = 1)
    (hb : E q p x y < (q:ℝ)^2 + (q+1:ℝ)^2) : critical q < p := by
  have hnear : ∀ᶠ u in 𝓝 p, E q u x y < (q:ℝ)^2 + (q+1:ℝ)^2 :=
    (energy_continuousAt x y hp).eventually_lt continuousAt_const hb
  obtain ⟨u, hup, hu0, hlow⟩ :=
    ((frequently_lt_nhds p).and_eventually ((eventually_gt_nhds hp).and hnear)).exists
  refine lt_of_le_of_lt ?_ hup
  apply csSup_le
  · exact ⟨0, fun _ hpos hneg => False.elim (not_lt_of_ge hpos.le hneg)⟩
  · intro b h
    exact le_of_not_gt fun hgt => not_le_of_gt hlow (h u hu0 hgt x y hu)

/-- The transition occurs strictly before exponent two. -/
theorem critical_lt_two (q : ℕ) (hq : 1 ≤ q) : critical q < 2 := by
  obtain ⟨x, y, hu, he⟩ := tight_attains_two q hq
  apply critical_lt_of_better (by norm_num) x y hu
  rw [he]
  linarith

end Distinctions
