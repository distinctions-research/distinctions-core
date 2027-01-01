module

public import Distinctions.Observer.ToneExchange
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-!
# Keeping only paths that never visited a marked input

Fix one phase for the whole run and attach it to the marked input
of each step. Averaging the output vector over a uniform register
with more entries than steps removes every path with at least one
mark. This includes paths that later return to the ordinary sector.

The bounds below use the mean of the squared distances. Squaring the
distance of the mean vector would give a different statistic.
-/

noncomputable section
namespace Distinctions.Observer.PhaseFilter

open Finset
open scoped InnerProductSpace

def phase (m i : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m) ^ i

theorem unit_phase {m : ℕ} (hm : 0 < m) (i : ℕ) : ‖phase m i‖ = 1 := by
  have h : Complex.exp (2 * Real.pi * Complex.I / m) ^ m = 1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'),
      Complex.exp_two_pi_mul_I]
  rw [phase, norm_pow, Complex.norm_eq_one_of_pow_eq_one h hm.ne', one_pow]

theorem cancel {m j : ℕ} (hp : 0 < j) (hj : j < m) :
    (∑ i ∈ range m, phase m i ^ j) = 0 := by
  have hm := hp.trans hj
  have hn : ¬(m : ℤ) ∣ (j : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun h => not_le_of_gt hj (Nat.le_of_dvd hp h)
  have h := ToneExchange.grid_eq hm (j : ℤ)
  rw [if_neg hn, ToneExchange.grid_as_rule] at h
  simp only [zpow_natCast, ← mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (A B : ℕ → E →ₗ[ℂ] E) (x : E)

/-- Unmarked columns A and marked columns B may vary in time. -/
def run (z : ℂ) : ℕ → E
  | 0 => x
  | n + 1 => A n (run z n) + z • B n (run z n)

/-- Unnormalized evolution with every marked input removed. -/
def quiet : ℕ → E
  | 0 => x
  | n + 1 => A n (quiet n)

/-- A marked step increments the exponent. No positive exponent can
wrap around the register under the stated bound. -/
theorem moments {m : ℕ} (n j : ℕ) (h : n + j < m) :
    (∑ i ∈ range m, phase m i ^ j • run A B x (phase m i) n) =
      if j = 0 then m • quiet A x n else 0 := by
  induction n generalizing j with
  | zero =>
    by_cases hj : j = 0
    · simp [hj, run, quiet]
    · simp only [run, if_neg hj, ← sum_smul, cancel (Nat.pos_of_ne_zero hj)
        (show j < m by omega), zero_smul]
  | succ n ih =>
    have step (i : ℕ) :
        phase m i ^ j • run A B x (phase m i) (n+1) =
        A n (phase m i ^ j • run A B x (phase m i) n) +
        B n (phase m i ^ (j+1) • run A B x (phase m i) n) := by
      rw [run, smul_add, smul_smul, pow_succ, map_smul, map_smul]
    simp_rw [step]
    rw [sum_add_distrib, ← map_sum, ← map_sum, ih j (by omega), ih (j+1) (by omega)]
    by_cases hj : j = 0 <;> simp [hj, quiet, map_nsmul]

theorem average {m n : ℕ} (h : n < m) :
    (∑ i ∈ range m, run A B x (phase m i) n) = m • quiet A x n := by
  simpa using moments A B x (m := m) n 0 (by omega)

theorem norm_run (hs : ∀ k y, ‖A k y‖ ^ 2 + ‖B k y‖ ^ 2 = ‖y‖ ^ 2)
    (ho : ∀ k y, ⟪A k y, B k y⟫_ℂ = 0) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖run A B x z n‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ‖run A B x z (n+1)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [run, norm_add_sq (𝕜 := ℂ), inner_smul_right, ho, mul_zero, map_zero,
        mul_zero, add_zero, norm_smul, hz, one_mul, hs, ih]
    nlinarith [norm_nonneg (run A B x z (n+1)), norm_nonneg x]


/-- The register is uniform. Its phase is unchanged between steps. -/
def meanError (u : E) (m n : ℕ) : ℝ :=
  (∑ i ∈ range m, ‖u - run A B x (phase m i) n‖ ^ 2) / m

variable [InnerProductSpace ℝ E]

/-- The identity uses only equal output norms and the unmarked overlap. -/
theorem mean_eq (u : E) {m n : ℕ} (h : n < m)
    (hn : ∀ i < m, ‖run A B x (phase m i) n‖ = ‖u‖) :
    meanError A B x u m n = 2 * (‖u‖ ^ 2 - ⟪u, quiet A x n⟫_ℝ) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv : (∑ i ∈ range m, ⟪u, run A B x (phase m i) n⟫_ℝ) =
      (m : ℝ) * ⟪u, quiet A x n⟫_ℝ := by
    rw [← inner_sum, average A B x h, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right]
  have hd (i : ℕ) (hi : i ∈ range m) :
      ‖u - run A B x (phase m i) n‖ ^ 2 =
        2 * ‖u‖ ^ 2 - 2 * ⟪u, run A B x (phase m i) n⟫_ℝ := by
    rw [norm_sub_sq_real, hn i (mem_range.mp hi)]
    ring
  rw [meanError, div_eq_iff hm, sum_congr rfl hd, sum_sub_distrib, sum_const,
    ← mul_sum, hv, card_range, nsmul_eq_mul]
  ring

/-- The last unmarked output may contain a fresh launch orthogonal to u.
Only the remaining vector y needs an overlap estimate. -/
theorem mean_bound (u y : E) {n : ℕ} {δ : ℝ}
    (hs : ∀ k v, ‖A k v‖ ^ 2 + ‖B k v‖ ^ 2 = ‖v‖ ^ 2)
    (ho : ∀ k v, ⟪A k v, B k v⟫_ℂ = 0)
    (hu : ‖x‖ = ‖u‖) (hl : ⟪u, quiet A x n - y⟫_ℝ = 0)
    (hy : 2 * (‖u‖ ^ 2 - ⟪u, y⟫_ℝ) ≤ 4 * δ) :
    meanError A B x u (n+1) n ≤ 4 * δ := by
  have hn (i : ℕ) (_ : i < n+1) : ‖run A B x (phase (n+1) i) n‖ = ‖u‖ :=
    (norm_run A B x hs ho (unit_phase (Nat.succ_pos n) i) n).trans hu
  rw [inner_sub_right, sub_eq_zero] at hl
  rw [mean_eq A B x u (Nat.lt_succ_self n) hn, hl]
  exact hy

end Distinctions.Observer.PhaseFilter
