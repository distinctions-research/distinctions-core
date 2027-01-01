module

public import UniformCount

@[expose] public section

/-!
# A factorial tail for short cycles in a uniform permutation

Expose the cycle of one marked letter. If its length is at most K,
the remaining deck loses at most one full block of K letters.
The resulting factorial estimate holds for all finite types of labels.
-/

open Finset
open scoped Nat

namespace ShuffleWalk

private theorem short_factorial_aux (K n : ℕ) (A : Type*) [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = n) :
    (short K A).card * (n / K)! ≤ n ! := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hq : n / K = 0
    · simpa only [hq, Nat.factorial_zero, mul_one, Fintype.card_perm, hA] using
        card_le_univ (short K A)
    have hK : 0 < K := Nat.pos_of_ne_zero fun e => hq (by simp [e])
    have hKn : K ≤ n := le_of_not_gt fun e => hq (Nat.div_eq_of_lt e)
    let c := (n / K - 1)!
    -- The recurrence accepts a bound on every smaller deck. Only sizes
    -- at least n-K enter its sum, so use the trivial count on the others.
    let b := fun t : ℕ => if n-K ≤ t then 1 else c
    have smaller : ∀ S : Finset A, 0 < S.card →
        c * (short K (Outside S)).card ≤
          b (Fintype.card A - S.card) * (Fintype.card A - S.card)! := by
      intro S hs
      rw [hA]
      by_cases he : n-K ≤ n-S.card
      · have hblock : n / K - 1 ≤ (n-S.card) / K := by
          rw [Nat.le_div_iff_mul_le hK, Nat.sub_mul, one_mul]
          exact (Nat.sub_le_sub_right (Nat.div_mul_le_self n K) K).trans he
        have hrec := ih (n-S.card) (by omega) (Outside S) ((outside_card S).trans (by rw [hA]))
        simp only [b, ite_eq_left he, one_mul]
        rw [mul_comm]
        exact (Nat.mul_le_mul_left _ (Nat.factorial_le hblock)).trans hrec
      · simp only [b, ite_eq_right he]
        apply Nat.mul_le_mul_left
        simpa only [Fintype.card_perm, outside_card, hA] using card_le_univ (short K (Outside S))
    have count := short_step K c b A smaller
    rw [hA, min_eq_left hKn] at count
    have sum_eq : (∑ k ∈ Icc 1 K, b (n-k)) = K := by
      calc
        _ = ∑ _k ∈ Icc 1 K, (1 : ℕ) := by
          refine sum_congr rfl fun k hk => ?_
          exact ite_eq_left (Nat.sub_le_sub_left (mem_Icc.mp hk).2 n)
        _ = K := by simp [Nat.card_Icc]
    rw [sum_eq] at count
    apply Nat.le_of_mul_le_mul_right _ hK
    rw [← Nat.mul_factorial_pred hq]
    calc
      _ = c * (short K A).card * (n / K * K) := by unfold c; ring
      _ ≤ c * (short K A).card * n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self n K)
      _ ≤ K * n ! := count
      _ = n ! * K := mul_comm _ _

/-- The number of permutations with every cycle of length at most K is at most
the deck factorial divided by the factorial of the number of full K-blocks. -/
theorem short_factorial (K : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (short K A).card * (Fintype.card A / K)! ≤ (Fintype.card A)! :=
  short_factorial_aux K _ A rfl

/-- Uniform probability of having no cycle longer than K. -/
theorem short_factorial_prob (K : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    ((short K A).card : ℝ) / ((Fintype.card A)! : ℝ) ≤
      1 / ((Fintype.card A / K)! : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (short_factorial K A)

end ShuffleWalk
