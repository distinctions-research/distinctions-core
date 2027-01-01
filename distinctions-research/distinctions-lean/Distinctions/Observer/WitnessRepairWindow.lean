module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# How many quiet returns can a history borrow?

Consider a track outside the permanently clean sector. Mark each dirty
launch. Its predecessor is bad and cannot itself be marked. The forward
calculation charges every prefix of a finite track, while the backward
calculation limits how many different starts can claim a quiet return.
-/

namespace Distinctions.Observer.WitnessRepair.Window
open Finset

structure Track where
  mark : ℕ → ℕ
  bad : ℕ → ℕ
  binary : ∀ i, bad i ≤ 1
  pair : ∀ i, mark i + mark (i+1) ≤ bad i

variable (f : Track)

def total (g : ℕ → ℕ) (i n : ℕ) : ℕ := ∑ j ∈ range n, g (i+j+1)
def loss (i n : ℕ) : ℕ := total f.bad i n
def good (i : ℕ) := 1 - f.bad i

theorem last (g : ℕ → ℕ) (i n : ℕ) :
    total g i (n+1) = total g i n + g (i+n+1) :=
  sum_range_succ _ _

theorem first (g : ℕ → ℕ) (i n : ℕ) :
    total g i (n+1) = g (i+1) + total g (i+1) n := by
  unfold total
  rw [sum_range_succ', add_comm]
  simp only [Nat.add_zero, Nat.add_succ, Nat.succ_add]

theorem packed (i n : ℕ) :
    2 * total f.mark i n + f.mark (i+n+1) ≤ loss f i n + f.mark (i+1) := by
  induction n with
  | zero => simp [total, loss]
  | succ n ih =>
    unfold loss at *
    rw [last, last f.bad, ← Nat.add_assoc i n 1]
    have := f.pair (i+n+1)
    omega

/-- Residual demand of a launch after k returns, charged only at quiet visits. -/
def charge (q i k : ℕ) :=
  f.mark i * good f (i+k) * (2*q - loss f i k)

def burden (n : ℕ) := ∑ j ∈ range n, loss f 0 (j+1)
def paid (q n : ℕ) := ∑ j ∈ range n, charge f q 0 (j+1)

/-- Twice the triangular number that remains available to bad visits. -/
def reserve (d : ℕ) := d * (d-1)

theorem spend (d : ℕ) : 2*(d-1) + reserve (d-1) = reserve d := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | k+2 => simp [reserve]; ring

theorem account (q n : ℕ) (launch : f.mark 0 = 1) :
    2*(2*q*n) + reserve (2*q - loss f 0 n) ≤
      2*(burden f n + paid f q n) + reserve (2*q) := by
  induction n with
  | zero => simp [loss, total, burden, paid]
  | succ n ih =>
    have h : loss f 0 (n+1) = loss f 0 n + f.bad (n+1) := by
      simp only [loss, last, Nat.zero_add]
    unfold burden paid at *
    rw [sum_range_succ, sum_range_succ (fun j => charge f q 0 (j+1)), Nat.mul_succ (2*q)]
    simp only [charge, good, launch, Nat.zero_add, one_mul] at *
    rcases (show f.bad (n+1) = 0 ∨ f.bad (n+1) = 1 from by
      have := f.binary (n+1); omega) with e|e
    · rw [e, Nat.sub_zero, one_mul, h, e, Nat.add_zero]
      omega
    · rw [e, Nat.sub_self, zero_mul, h, e, ← Nat.sub_sub]
      have := spend (2*q - loss f 0 n)
      omega

theorem forward (q n : ℕ) :
    2*q*n*f.mark 0 ≤ f.mark 0 * burden f n + paid f q n + q*(2*q-1)*f.mark 0 := by
  have m := f.pair 0
  have b := f.binary 0
  rcases (show f.mark 0 = 0 ∨ f.mark 0 = 1 by omega) with z|z
  · simp [z]
  · have h := account f q n z
    rw [show reserve (2*q) = 2*(q*(2*q-1)) by rw [reserve, Nat.mul_assoc]] at h
    rw [z, one_mul, mul_one, mul_one]
    omega

def claims (q n j : ℕ) := ∑ k ∈ range j, charge f q (n-1-k) (k+1)

theorem claim_step (q i j : ℕ) :
    charge f q i (j+1) + reserve (q+1 - total f.mark i (j+1) - f.mark i) ≤
      reserve (q+1 - total f.mark i (j+1)) := by
  have m := f.pair i
  have h := f.binary i
  unfold charge
  rcases (show f.mark i = 0 ∨ f.mark i = 1 by omega) with e|e
  · simp [e]
  · rw [e, one_mul]
    have p := packed f i (j+1)
    have lim := Nat.mul_le_mul_right (2*q - loss f i (j+1))
      (show good f (i+(j+1)) ≤ 1 by unfold good; omega)
    rw [one_mul] at lim
    have := spend (q+1 - total f.mark i (j+1))
    omega

theorem cap (q n j : ℕ) (bound : j ≤ n) (quiet : f.mark n = 0) :
    claims f q n j + reserve (q+1 - f.mark (n-j) - total f.mark (n-j) j) ≤ reserve (q+1) := by
  induction j with
  | zero => simp [claims, total, quiet]
  | succ j ih =>
    specialize ih (by omega)
    let i := n-1-j
    have a : n-(j+1) = i := by unfold i; omega
    have b : n-j = i+1 := by unfold i; omega
    rw [b] at ih
    rw [a]
    unfold claims at *
    rw [sum_range_succ]
    have d := claim_step f q i j
    rw [first, ← Nat.sub_sub, Nat.sub_right_comm _ (total _ _ _) (f.mark i)] at d
    rw [first, ← Nat.sub_sub]
    rw [Nat.sub_right_comm _ (f.mark i) (f.mark (i+1))]
    change (∑ k ∈ range j, charge f q (n-1-k) (k+1)) + charge f q i (j+1) + _ ≤ _
    omega

theorem backward (q n : ℕ) : claims f q n n ≤ (q+1)*q * good f n := by
  have b := f.binary n
  rcases (show f.bad n = 0 ∨ f.bad n = 1 by omega) with e|e
  · have h := cap f q n n le_rfl (by have := f.pair n; omega)
    rw [good, e, Nat.sub_zero, mul_one]
    rw [show (q+1)*q = reserve (q+1) by simp [reserve]]
    omega
  · have z : claims f q n n = 0 := by
      apply sum_eq_zero
      intro k hk
      have : n-1-k+(k+1) = n := by have := mem_range.mp hk; omega
      simp [charge, good, this, e]
    omega

end Distinctions.Observer.WitnessRepair.Window
