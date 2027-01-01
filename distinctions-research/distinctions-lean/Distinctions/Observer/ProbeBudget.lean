module

public import Distinctions.Observer.ProbeScale
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Charging a block to its probe

With a fixed hidden path, the disagreement slots are fixed before the
probe location is drawn. Count all choices of probe. Then telescope
the lengths of the detected blocks and the number of completed blocks
on each path. The two sums use different clocks.
-/

noncomputable section
namespace Distinctions.Observer.ProbeScale

open Finset Real

/-- Ordinary errors on a block with a uniform probe. Before the probe
use the entry prediction. Afterwards use the value at the probe.
The sum is over probe positions and includes no paid probe error. -/
def errors {L : ℕ} (s : Finset (Fin L)) (i : Fin L) : ℕ :=
  (s.filter (· < i)).card +
    ((univ.filter fun k : Fin L => i < k ∧ ((k ∈ s) ↔ (i ∉ s)))).card

theorem one_probe {L : ℕ} (s : Finset (Fin L)) (i : Fin L) :
    errors s i ≤ s.card + if i ∈ s then L else 0 := by
  unfold errors
  by_cases h : i ∈ s
  · rw [if_pos h]
    exact Nat.add_le_add (card_filter_le _ _) ((card_le_univ _).trans (by simp))
  · rw [if_neg h,add_zero,← card_union_of_disjoint]
    · apply card_le_card
      intro k hk
      simp only [mem_union,mem_filter,mem_univ,true_and] at hk
      exact hk.elim And.left (fun g => g.2.mpr h)
    · rw [disjoint_left]
      intro k hk hj
      exact (lt_asymm (mem_filter.mp hk).2 (mem_filter.mp hj).2.1)

theorem uniform {L : ℕ} (s : Finset (Fin L)) :
    ∑ i, errors s i ≤ 2 * L * s.card := by
  apply (sum_le_sum (s := univ) fun i _ => one_probe s i).trans
  rw [sum_add_distrib,← sum_filter]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [show univ.filter (fun i => i ∈ s) = s by ext; simp]
  exact le_of_eq (by ring)

theorem detected {t j m : ℕ} (ht : t ≤ m) :
    (width t j : ℝ) ≤ 4 + 2 * √(m : ℝ) * (√((j:ℝ)+1) - √(j:ℝ)) := by
  have hi := Real.sqrt_le_sqrt (show (j:ℝ) ≤ (j:ℝ)+1 by linarith)
  rcases (certificate t j).1 with h|h
  · rw [h]
    exact le_add_of_le_of_nonneg (by norm_num) (mul_nonneg (by positivity) (sub_nonneg.mpr hi))
  have hc : (width t j : ℝ)^2 * ((j:ℝ)+1) ≤ m := by exact_mod_cast h.trans ht
  have ha : (width t j : ℝ) * √((j:ℝ)+1) ≤ √(m:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rwa [mul_pow,Real.sq_sqrt (by positivity)]
  have hb := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (width t j))
  have hq := mul_le_mul_of_nonneg_right (show (width t j : ℝ) *
      (√((j:ℝ)+1) + √(j:ℝ)) ≤ 2 * √(m:ℝ) by linarith)
    (sub_nonneg.mpr hi)
  have he : (√((j:ℝ)+1) + √(j:ℝ)) * (√((j:ℝ)+1) - √(j:ℝ)) = 1 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (j:ℝ)+1),
      Real.sq_sqrt (by positivity : 0 ≤ (j:ℝ))]
  rw [mul_assoc (width t j : ℝ),he,mul_one] at hq
  linarith

theorem detected_sum (m K : ℕ) (t : ℕ → ℕ) (h : ∀ j < K, t j ≤ m) :
    ∑ j ∈ range K, (width (t j) j : ℝ) ≤ 4*K + 2*√(m:ℝ)*√(K:ℝ) := by
  refine (sum_le_sum (s := range K) (fun j hj => detected (j := j) (h j (mem_range.mp hj)))).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have ha := sum_range_sub (fun j : ℕ => √(j:ℝ)) K
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Real.sqrt_zero,sub_zero] at ha
  rw [ha,sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

end Distinctions.Observer.ProbeScale
