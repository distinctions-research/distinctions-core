module

public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Counting sectors and exposed singlets

Index the spin n/2−r by r. Each copy has n−2r+1 magnetic
positions. The multiplicities are the binomial differences for
n spins and for the remaining n−2 when the exposed pair is in
its singlet. This file proves the arithmetic of that decomposition.
-/

namespace Distinctions.Observer.EncounterCycle
open Finset

def copies (n r : ℕ) : ℕ :=
  n.choose r - (if r = 0 then 0 else n.choose (r-1))

def ready (n r : ℕ) : ℕ := if r = 0 then 0 else copies (n-2) (r-1)

def mass (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ r ∈ range (n/2+1), (n-2*r+1) * f r

def deficit (v n : ℕ) : ℕ := mass n fun r => copies n r - v * ready n r

theorem initial_segment {n k : ℕ} (hk : k ≤ n/2) :
    ∑ r ∈ range (k+1), copies n r = n.choose k := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    have h := Nat.choose_le_succ_of_lt_half_left (n := n) (r := k) (by omega)
    rw [sum_range_succ, ih (by omega)]
    simp only [copies, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    omega

theorem weight_slice {n k : ℕ} (hk : k ≤ n) :
    ∑ r ∈ range (n/2+1), (if r ≤ k ∧ k ≤ n-r then copies n r else 0) =
      n.choose k := by
  have eq : (range (n/2+1)).filter (fun r => r ≤ k ∧ k ≤ n-r) =
      range (min k (n-k)+1) := by
    ext r
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,eq,initial_segment (by omega)]
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,Nat.choose_symm hk]

theorem total (n : ℕ) : mass n (copies n) = 2^n := by
  rw [←Nat.sum_range_choose, mass]
  have e (k : ℕ) (hk : k ∈ range (n+1)) := (weight_slice (n := n) (k := k)
    (by rw [mem_range] at hk; omega)).symm
  rw [sum_congr rfl e, sum_comm (s := range (n+1))]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  have eq : (range (n+1)).filter (fun k => r ≤ k ∧ k ≤ n-r) = Icc r (n-r) := by
    ext k
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  rw [←sum_filter,eq,sum_const,Nat.card_Icc]
  change _ = (n-r+1-r) * copies n r
  congr 1
  omega

theorem total_ready {n : ℕ} (hn : 2 ≤ n) : mass n (ready n) = 2^(n-2) := by
  rw [← total (n-2),mass,mass,sum_range_succ']
  simp only [ready, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, mul_zero, add_zero]
  rw [show n/2=(n-2)/2+1 by omega]
  apply sum_congr rfl
  intro r _
  rw [show n-2*(r+1)+1=n-2-2*r+1 by omega]

theorem highest (v n : ℕ) : n+1 ≤ deficit v n := by
  let f := fun r => (n-2*r+1) * (copies n r - v * ready n r)
  have h := single_le_sum (s := range (n/2+1)) (f := f) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ range (n/2+1) by simp)
  have he : f 0 = n+1 := by simp [f,copies,ready]
  rw [he] at h
  exact h

theorem few {v n : ℕ} (hn : 2 ≤ n) :
    2^n ≤ deficit v n + v * 2^(n-2) := by
  rw [←total n,←total_ready hn,deficit,mass,mass,mass,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [mul_left_comm v,←mul_add]
  apply Nat.mul_le_mul_left
  omega

end Distinctions.Observer.EncounterCycle
