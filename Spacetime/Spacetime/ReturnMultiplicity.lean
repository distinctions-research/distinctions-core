module

public import Spacetime.C20Return
public import Mathlib.Data.Nat.Choose.Basic

/-! Solve the pair recurrence from C20 with its exceptional zero-spin boundary.
These are counts, independent of any physical realization or return-time law. -/
@[expose] public section
namespace Distinctions.C20

theorem ballot (n j : ℕ) :
    b n j + (2*n).choose (n+j+1) = (2*n).choose (n+j) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j => simp [b, one, Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    cases j with
    | zero =>
      simp only [Nat.add_zero, b, trip, Nat.choose_succ_succ' (2*n+1)]
      have e := Nat.choose_symm_half n
      rw [← e, Nat.choose_succ_succ', Nat.choose_succ_succ']
      have h := ih 0
      simp only [Nat.add_zero] at h
      have g := ih 1
      omega
    | succ j =>
      rw [show n+1+(j+1) = n+j+1+1 by omega]
      simp only [b, trip, Nat.choose_succ_succ']
      have h := ih j
      have g := ih (j+1)
      have f := ih (j+1+1)
      simp only [← Nat.add_assoc] at g f
      rw [show j+2=j+1+1 by omega, show n+j+2=n+j+1+1 by omega]
      omega

def catalanCount (n : ℕ) := (2*n).choose n / (n+1)

theorem central (n : ℕ) : b n 0 * (n+1) = (2*n).choose n := by
  have h := ballot n 0
  simp only [Nat.add_zero] at h
  have w := Nat.choose_succ_right_eq (2*n) n
  rw [show 2*n-n=n by omega] at w
  have g := congrArg (fun x => x * (n+1)) h
  simp only [Nat.add_mul, w] at g
  rw [Nat.mul_succ ((2*n).choose n)] at g
  omega

theorem closed_count (n : ℕ) : b n 0 = catalanCount n := by
  unfold catalanCount
  rw [← central, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem runs_closed (k : ℕ) :
    total k (fun i => c (1+i) (k-1-i)) + a (1+k) 0 =
    catalanCount (k+1) - catalanCount k := by
  rw [run_count, closed_count, closed_count]

theorem movement_closed (k : ℕ) :
    weighted 1 k + a (k+2) 0 + catalanCount (k+1) = catalanCount (k+2) := by
  have h := convolution 0 (k+1)
  rw [c_left, c_left, Nat.zero_add, ← transfer, show 1+k+1=k+2 by omega] at h
  rw [← closed_count, ← closed_count]
  rw [show k+1+1=k+2 by omega] at h
  omega

theorem five_pairs : b 5 0 = 42 ∧ b 2 0 * b 3 0 = 10 := by
  simp only [closed_count]
  decide

end Distinctions.C20
