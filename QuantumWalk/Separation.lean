module

public import Comparison
public import Factorial

@[expose] public section

/-!
# Uniform separation, with an explicit finite threshold

For every positive integer r a single test works for every observation
and every real cycle-type Hamiltonian, once the deck has at least 1600 r²
letters. It works against any law bounded by twice uniform pointwise.
-/

open Equiv Finset Filter Topology
open scoped Nat
noncomputable section
namespace ShuffleWalk

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem cutoff_estimates (r n : ℕ) (hr : 0 < r) (hn : 1600*r^2 ≤ n) :
    16 ≤ n/(4*r)+1 ∧ 100*n ≤ (n/(4*r)+1)^2 ∧ 2*r ≤ n/(4*r)+1 := by
  have h4 : 0 < 4*r := by omega
  have hr2 : r ≤ r^2 := by simpa [sq] using Nat.mul_le_mul_left r hr
  have hl : 400*r ≤ n/(4*r) := (Nat.le_div_iff_mul_le h4).mpr (by
    rw [show 400*r*(4*r) = 1600*r^2 by ring]
    exact hn)
  refine ⟨by omega, ?_, by omega⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos h4 2)
  calc
    100*n*(4*r)^2 = (1600*r^2)*n := by ring
    _ ≤ n^2 := by rw [sq n]; exact Nat.mul_le_mul_right _ hn
    _ ≤ _ := by
      rw [← mul_pow, mul_comm (n/(4*r)+1)]
      exact Nat.pow_le_pow_left (Nat.lt_mul_div_succ n h4).le 2

theorem errors (n r : ℕ) (hr : 0 < r) (hn : 1600*r^2 ≤ n) :
    1 / ((n/(4*r)+1 : ℕ) : ℝ) + 2 * ((n/(4*r) : ℕ) : ℝ) / n ≤ 1 / (r : ℝ) := by
  obtain ⟨_,_,he⟩ := cutoff_estimates r n hr hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hrr : 0 < (r : ℝ) := by positivity
  have e : (1:ℝ) / ((n/(4*r)+1 : ℕ) : ℝ) ≤ 1/(2*r) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast he)
  have u : 2 * ((n/(4*r) : ℕ) : ℝ) / n ≤ 1/(2*r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h : ((n/(4*r) : ℕ) : ℝ) * (4 * r) ≤ n := by
      exact_mod_cast Nat.div_mul_le_self n (4*r)
    linarith only [h]
  apply (add_le_add e u).trans
  apply le_of_eq
  rw [← add_div, show (1:ℝ)+1 = 2 by norm_num, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Uniform over observation times, horizons, kernels and comparison laws.
The latter include uniformity on a parity class. -/
theorem separation (f : Multiset ℕ → ℝ) (o : Observation) (q : Perm A → ℝ)
    (hq : ∑ g, q g = 1) (hdom : ∀ g, q g ≤ 2 * uniform (Perm A) g)
    (r : ℕ) (hr : 0 < r) (hn : 1600*r^2 ≤ Fintype.card A) :
    1 - 1 / (r : ℝ) ≤ tv (law f o) q := by
  obtain ⟨hm,hk,_⟩ := cutoff_estimates r _ hr hn
  have hpos : 0 < Fintype.card A := lt_of_lt_of_le (by positivity) hn
  apply le_trans _ (comparison f o q hq 2 (by norm_num) hdom
    (Fintype.card A / (4*r)) (tail_bound _ _ hm hk) (uniform_short _ hpos))
  rw [← mul_div_assoc]
  linarith only [errors _ r hr hn]

/-- The real TV limit follows even if we change the law, observation time
or averaging horizon with the size of the deck. -/
theorem separation_limit (f : ℕ → Multiset ℕ → ℝ) (o : ℕ → Observation)
    (q : (n : ℕ) → Perm (Fin n) → ℝ) (hq : ∀ n, ∑ g, q n g = 1)
    (hpos : ∀ n g, 0 ≤ q n g)
    (hdom : ∀ n g, q n g ≤ 2 * uniform (Perm (Fin n)) g) :
    Tendsto (fun n => tv (law (f n) (o n)) (q n)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt hε
  apply eventually_atTop.mpr
  refine ⟨1600*(r+1)^2, fun n hn => ?_⟩
  have hi := tv_le_one _ _ (law_sum (f n) (o n)) (hq n) (law_nonneg _ _) (hpos n)
  have lo := separation (f n) (o n) (q n) (hq n) (hdom n) (r+1) (by omega)
    (by simpa only [Fintype.card_fin] using hn)
  rw [Nat.cast_add, Nat.cast_one] at lo
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi)]
  linarith only [hr, lo]

theorem uniform_limit (f : ℕ → Multiset ℕ → ℝ) (o : ℕ → Observation) :
    Tendsto (fun n => tv (law (f n) (o n)) (uniform (Perm (Fin n)))) atTop (𝓝 1) := by
  apply separation_limit _ _ _ (fun _ => uniform_sum _) (fun _ => uniform_nonneg _)
  exact fun _ g => le_mul_of_one_le_left (uniform_nonneg _ g) (by norm_num)

end ShuffleWalk
