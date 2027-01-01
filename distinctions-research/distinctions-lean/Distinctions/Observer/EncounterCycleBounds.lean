module

public import Distinctions.Observer.EncounterCycleRatio
public import Distinctions.Observer.EncounterCyclePacking

@[expose] public section

/-!
# Exact exclusions on tracial input

All weights here are unnormalized integers on the 2^n spin labels.
The bound on rounding is in units of magnetic dimension, not in
units of multiplicity. The cutoff tests use k = twice the spin.
-/

namespace Distinctions.Observer.EncounterCycle
open Finset

variable {n r : ℕ}

theorem threshold (v : ℕ) (hn : 2 ≤ n) (hr : 2*r ≤ n) :
    v * ready n r < copies n r ↔
      v * (r * (n-r+1)) < n * (n-1) := by
  rw [←Nat.mul_lt_mul_right (Nat.mul_pos (show 0 < n by omega) (show 0 < n-1 by omega)),
    mul_assoc,ratio hr,mul_left_comm v,Nat.mul_lt_mul_left (positive hr)]

theorem cutoffs (hn : 2 ≤ n) (hr : 2*r ≤ n) :
    (4 * ready n r < copies n r ↔ 3*n < (n-2*r)*(n-2*r+2)) ∧
    (5 * ready n r < copies n r ↔ n*(n+14) < 5*((n-2*r)*(n-2*r+2))) ∧
    (6 * ready n r < copies n r ↔ n*(n+8) < 3*((n-2*r)*(n-2*r+2))) := by
  have h : 4 * (r * (n-r+1)) + (n-2*r)*(n-2*r+2) = n*(n+2) := by
    set k := n-2*r
    have eq : n-r = k+r := by omega
    rw [eq,show n=k+2*r by omega]
    ring
  have g : n*(n-1)+n=n*n := by
    rw [←mul_add_one,Nat.sub_add_cancel (by omega)]
  rw [threshold _ hn hr,threshold _ hn hr,threshold _ hn hr]
  simp only [mul_add] at h ⊢
  omega

def badFive (n : ℕ) := mass n fun r => (five (copies n r) (ready n r)).idle
def retained (n : ℕ) := mass n fun r => (five (copies n r) (ready n r)).fixed
def badSix (n : ℕ) := mass n fun r => (six (copies n r) (ready n r)).bad
def flipped (n : ℕ) := mass n fun r => 2*(six (copies n r) (ready n r)).pairs

def allowance (n : ℕ) := mass n fun _ => 1

theorem weight_bound (n : ℕ) :
    allowance n ≤ (n/2+1)*(n+1) := by
  have he : (n/2+1)*(n+1) = ∑ _ ∈ range (n/2+1), (n+1) := by
    rw [sum_const,card_range]; rfl
  rw [he,allowance,mass]
  exact sum_le_sum fun _ _ => by rw [mul_one]; omega

theorem weighted {v b : ℕ} {f : ℕ → ℕ}
    (h : ∀ r, 2*r ≤ n →
      copies n r - v*ready n r ≤ f r ∧ f r ≤ copies n r - v*ready n r+b) :
    deficit v n ≤ mass n f ∧ mass n f ≤ deficit v n + b * allowance n := by
  constructor
  · unfold deficit mass
    apply sum_le_sum
    exact fun i hi => Nat.mul_le_mul_left _ (h i (by rw [mem_range] at hi; omega)).1
  · unfold deficit allowance mass
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_one,mul_comm b,←mul_add]
    exact Nat.mul_le_mul_left _ (h i (by rw [mem_range] at hi; omega)).2

theorem five_bounds (n : ℕ) :
    deficit 5 n ≤ badFive n ∧ badFive n ≤ deficit 5 n + 3 * allowance n :=
  weighted (f := fun r => (five (copies n r) (ready n r)).idle) fun _ _ => five_error _ _

theorem six_bounds (hn : 4 ≤ n) :
    deficit 6 n ≤ badSix n ∧ badSix n ≤ deficit 6 n + 11 * allowance n :=
  weighted (f := fun r => (six (copies n r) (ready n r)).bad)
    fun _ hr => six_error (at_most_half hn hr)

theorem persistence (hn : 4 ≤ n) : 16 * retained n = 2^n + 4 * badFive n := by
  have h : 5 * mass n (ready n) + badFive n = mass n (copies n) + 4 * retained n := by
    unfold retained badFive mass
    rw [mul_sum,mul_sum,←sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have hs := at_most_half hn (show 2*i ≤ n by omega)
    rw [mul_left_comm 5,mul_left_comm 4,←mul_add,←mul_add,accounting (by omega)]
  rw [total_ready (by omega),total] at h
  have p : 2^n = 4*2^(n-2) := by
    calc
      2^n = 2^(2+(n-2)) := by rw [show 2+(n-2)=n by omega]
      _ = _ := by rw [pow_add]; rfl
  omega

end Distinctions.Observer.EncounterCycle
