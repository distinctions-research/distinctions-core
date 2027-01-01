module

public import Distinctions.Observer.RallyGasRuns

@[expose] public section

/-!
# A rational certificate for the run lifetime

At cutoff n+1 the denominator is 36 · 9^n. A quadratic expression in two
consecutive Fibonacci numbers accounts exactly for the missing tail.
-/

namespace Distinctions.Observer.RallyGas.Trail

/-- Numerator of the sum of the first n+1 survival probabilities.
Increasing the cutoff multiplies each old denominator by nine. -/
def partialMean : Nat → Nat
  | 0 => episodes 1
  | n+1 => 9 * partialMean n + episodes (n+2)

def remainder (n : Nat) :=
  36 * fib n ^ 2 + 81 * fib n * fib (n+1) + 599 * fib (n+1) ^ 2

theorem telescope (n : Nat) :
    275 * episodes (n+2) + remainder (n+1) = 9 * remainder n := by
  have h := return_law n
  rw [fib_add_two] at h
  unfold remainder
  rw [show n+1+1 = n+2 by rfl, fib_add_two]
  calc
    _ = 275 * (episodes (n+2) + (fib n + fib (n+1)) ^ 2) +
        (324 * fib n ^ 2 + 729 * fib n * fib (n+1) + 441 * fib (n+1) ^ 2) := by ring
    _ = _ := by rw [h]; ring

theorem mean_exact (n : Nat) :
    275 * partialMean n + remainder n = 2524 * 9 ^ n := by
  induction n with
  | zero => rw [partialMean, first_return]; rfl
  | succ n ih =>
    rw [partialMean, pow_succ]
    have h := telescope n
    omega

theorem double_bound (n : Nat) : fib n ≤ 2 ^ n ∧ fib (n+1) ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, show n+1+1 = n+2 by rfl, fib_add_two]
    omega

theorem remainder_bound (n : Nat) : remainder n ≤ 716 * 4 ^ n := by
  obtain ⟨ha,hb⟩ := double_bound n
  have hx := Nat.mul_le_mul ha ha
  have hy := Nat.mul_le_mul hb hb
  have hz := Nat.mul_le_mul ha hb
  rw [← show (2:Nat)*2 = 4 by rfl, mul_pow]
  unfold remainder
  rw [pow_two, pow_two, Nat.mul_assoc 81]
  omega

/-- The gap between 631/2475 and the mean truncated after n+1 returns
lies in [0, 2⁻ⁿ]. Both inequalities are cleared of denominators. -/
theorem mean_certificate (n : Nat) :
    2475 * partialMean n ≤ 631 * (36 * 9 ^ n) ∧
    2 ^ n * (631 * (36 * 9 ^ n) - 2475 * partialMean n) ≤
      2475 * (36 * 9 ^ n) := by
  have e := mean_exact n
  constructor
  · omega
  rw [show 631 * (36 * 9 ^ n) - 2475 * partialMean n = 9 * remainder n by omega]
  calc
    _ ≤ 2 ^ n * (9 * (716 * 4 ^ n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (remainder_bound n))
    _ = (9 * 716) * (2 * 4) ^ n := by rw [mul_pow]; ring
    _ ≤ 2475 * 36 * 9 ^ n := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (by decide) n)
    _ = _ := by rw [Nat.mul_assoc]

/-- No finite length is forbidden. Even so, the chance of reaching n+2
is at most 2⁻ⁿ, by the same elementary Fibonacci bound. -/
theorem long_runs (n : Nat) :
    0 < episodes (n+2) ∧ 2 ^ n * episodes (n+2) ≤ 4 * 9 ^ (n+2) := by
  have law := return_law n
  constructor
  · have h (k : Nat) : fib k ≤ fib (k+1) ∧ 0 < fib (k+1) := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [show k+1+1 = k+2 by rfl, fib_add_two]
        omega
    have h1 := Nat.mul_le_mul (h n).1 (h n).1
    have h2 := Nat.mul_le_mul (h n).1 (Nat.le_refl (fib (n+1)))
    have h3 := Nat.mul_pos (h n).2 (h n).2
    rw [fib_add_two, pow_two, pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm (fib (n+1)) (fib n)] at law
    omega
  · have h := (double_bound n).2
    have le : episodes (n+2) ≤ 18 * 4 ^ n := by
      have hs := Nat.mul_le_mul h h
      rw [← show (2:Nat)*2 = 4 by rfl, mul_pow]
      rw [pow_two (fib (n+1))] at law
      omega
    calc
      _ ≤ 2 ^ n * (18 * 4 ^ n) := Nat.mul_le_mul_left _ le
      _ = 18 * (2 * 4) ^ n := by rw [mul_pow]; ring
      _ ≤ 18 * 9 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n)
      _ ≤ _ := by rw [pow_add]; omega

theorem first_four :
    episodes 1 = 7 ∧ episodes 2 = 17 ∧ episodes 3 = 14 ∧ episodes 4 = 63 := by
  have h := return_law 0
  have i := return_law 1
  have j := return_law 2
  change episodes 2 + 1 = 18 at h
  change episodes 3 + 4 = 18 at i
  change episodes 4 + 9 = 72 at j
  exact ⟨first_return, by omega, by omega, by omega⟩

end Distinctions.Observer.RallyGas.Trail
