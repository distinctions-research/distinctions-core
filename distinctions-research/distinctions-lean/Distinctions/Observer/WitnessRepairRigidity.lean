module

public import Distinctions.Observer.WitnessRepairCycle

@[expose] public section

/-!
# Three successive optima identify one visible failure bit

The discrete second difference of the prefix objective is the mass of
failures at one visit. When the benchmark is a single trajectory, this
mass is either zero or the entire launch mass. Joint minimizers therefore
have the same public schedule at every visit with three adjacent equalities.
-/

namespace Distinctions.Observer.WitnessRepair.Window
open Finset

variable {Ω : Type} [Fintype Ω] (s : Sample Ω)

def running (n : ℕ) := count s (fun f => f.mark 0 * loss f 0 n)
def event (n : ℕ) := count s (fun f => f.mark 0 * f.bad n)

theorem difference (n : ℕ) : cost s (n+1) = cost s n + running s (n+1) := by
  simp only [cost, burden, sum_range_succ, Nat.mul_add, running, count_add]

theorem second (n : ℕ) : running s (n+1) = running s n + event s (n+1) := by
  simp only [running, loss, last, Nat.zero_add, Nat.mul_add, event, count_add]

theorem exposed (x : Ω) (pos : 0 < s.mass x) (start : (s.path x).mark 0 = 1)
    (f : Track) (j : ℕ) (h : event s j = f.bad j * starts s) :
    (s.path x).bad j = f.bad j := by
  have eq : (∑ y, s.mass y * (s.path y).mark 0 * ((s.path y).bad j : ℝ)) =
      ∑ y, s.mass y * (s.path y).mark 0 * (f.bad j : ℝ) := by
    rw [← sum_mul]
    simpa only [event, starts, count, Nat.cast_mul, ← mul_assoc, mul_comm (f.bad j : ℝ)] using h
  have unit := f.binary j
  rcases (show f.bad j = 0 ∨ f.bad j = 1 by omega) with z|z
  · rw [z] at eq ⊢
    simp only [Nat.cast_zero, mul_zero, sum_const_zero] at eq
    have u := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (s.positive i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))).mp eq x (mem_univ _)
    simpa [start, pos.ne'] using u
  · rw [z] at eq ⊢
    have u : (∑ y, s.mass y * (s.path y).mark 0 * (1 - ((s.path y).bad j : ℝ))) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      rw [eq, Nat.cast_one, sub_self]
    have one := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (s.positive i) (Nat.cast_nonneg _))
      (sub_nonneg.mpr (show ((s.path i).bad j : ℝ) ≤ 1 by exact_mod_cast (s.path i).binary j)))).mp
        u x (mem_univ _)
    have v : 1 - ((s.path x).bad j : ℝ) = 0 := by simpa [start, pos.ne'] using one
    exact_mod_cast (sub_eq_zero.mp v).symm

theorem forced (k n : ℕ)
    (same : ∀ i, n ≤ i → i ≤ n+2 → cost s i = cost (Cycle.bank k) i * starts s)
    (x : Ω) (pos : 0 < s.mass x) (start : (s.path x).mark 0 = 1) :
    (s.path x).bad (n+2) = (Cycle.path k 0).bad (n+2) := by
  apply exposed s x pos start
  have h (i : ℕ) (lo : n ≤ i) (hi : i ≤ n+1) :
      running s (i+1) = (loss (Cycle.path k 0) 0 (i+1) : ℝ) * starts s := by
    have e := difference s i
    rw [same _ (by omega) (by omega), same i lo (by omega), Cycle.counted, Cycle.counted,
      burden, sum_range_succ, Nat.cast_add, add_mul] at e
    exact (add_left_cancel e).symm
  have e := second s (n+1)
  rw [h (n+1) (by omega) le_rfl, h n le_rfl (by omega), loss, last, Nat.zero_add,
    Nat.cast_add, add_mul] at e
  exact (add_left_cancel e).symm

end Distinctions.Observer.WitnessRepair.Window
