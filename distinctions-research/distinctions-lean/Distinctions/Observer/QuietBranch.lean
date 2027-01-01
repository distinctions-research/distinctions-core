module

public import Distinctions.Observer.PreservedTest
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# How much can a sequence of missed triggers change the state?

Compare the nominal input x with the unnormalized branch on which every
test has missed. For each real t the two states x − t y before and after
one step have the same component outside that step's trigger subspace.
The resulting exact identity needs no commutation between tests.
-/

noncomputable section
namespace Distinctions.Observer.QuietBranch

open Finset PreservedTest
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : ℕ → E →ₗ[ℝ] E) (x : E)

def survive : ℕ → E
  | 0 => x
  | n + 1 => survive n - P n (survive n)

def budget (n : ℕ) := ∑ i ∈ range n, ‖P i x‖^2

theorem step {Q : E →ₗ[ℝ] E} (hq : Sharp Q) (y : E) (t : ℝ) :
    ‖x - t • (y - Q y)‖^2 + ‖Q (x - t • y)‖^2 =
    ‖x - t • y‖^2 + ‖Q x‖^2 := by
  have h := hq.split (x - t • (y - Q y))
  rw [show Q (x - t • (y - Q y)) = Q x by
       rw [map_sub, map_smul, map_sub, hq.idem, sub_self, smul_zero, sub_zero],
      show x - t • (y - Q y) - Q x = x - t • y - Q (x - t • y) by
        rw [map_sub, map_smul, smul_sub]; abel] at h
  linarith only [h, hq.split (x - t • y)]

variable {P} (hp : ∀ i, Sharp (P i))
include hp

theorem balance (t : ℝ) (n : ℕ) :
    ‖x - t • survive P x n‖^2 +
      ∑ i ∈ range n, ‖P i (x - t • survive P x i)‖^2 =
    ‖x - t • x‖^2 + budget P x n := by
  induction n with
  | zero => simp [survive, budget]
  | succ n ih =>
    rw [survive, sum_range_succ, show budget P x (n+1) = budget P x n + ‖P n x‖^2 by
      rw [budget, budget, sum_range_succ]]
    linarith only [ih, step x (hp n) (survive P x n) t]

theorem drift (n : ℕ) : ‖x - survive P x n‖^2 ≤ budget P x n := by
  have h := balance x hp 1 n
  rw [one_smul, one_smul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  rw [← h]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)

/-- The usual four-times bound pays for the coherent overlap and still
leaves the entire squared displacement of the surviving branch. -/
theorem coherent (n : ℕ) :
    2 * (‖x‖^2 - ⟪x, survive P x n⟫) + ‖x - survive P x n‖^2 ≤ 4 * budget P x n := by
  have h := (le_add_of_nonneg_right (sum_nonneg fun i (_ : i ∈ range n) =>
    sq_nonneg ‖P i (x - (1/2 : ℝ) • survive P x i)‖)).trans_eq (balance x hp (1/2) n)
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at h ⊢
  linarith

theorem overlap (n : ℕ) :
    2 * (‖x‖^2 - ⟪x, survive P x n⟫) ≤ 4 * budget P x n :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (coherent x hp n)

end Distinctions.Observer.QuietBranch
