module

public import Distinctions.Observer.EncounterCycleSpin

@[expose] public section

/-!
# The exact boundary between sufficient and deficient rank

The spin index k below equals twice the total spin. The five
and six visit thresholds are integer tests, including equality.
-/

namespace Distinctions.Observer.EncounterCycle

variable {n r : ℕ}

theorem copies_formula (hr : 2*r ≤ n) :
    copies n r * (n-r+1) = n.choose r * (n-2*r+1) := by
  cases r with
  | zero => simp [copies]
  | succ r =>
    have p := Nat.choose_succ_right_eq n r
    simp only [copies, Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    rw [show n-r.succ+1 = n-r by omega, Nat.sub_mul,← p,
      show n-r=(n-2*r.succ+1)+(r+1) by omega,mul_add,Nat.add_sub_cancel]

theorem positive (hr : 2*r ≤ n) : 0 < copies n r := by
  have h := Nat.mul_pos (Nat.choose_pos (show r ≤ n by omega))
    (Nat.succ_pos (n-2*r))
  rw [←copies_formula hr] at h
  exact Nat.pos_of_mul_pos_right h

theorem ratio (hr : 2*r ≤ n) :
    ready n r * (n * (n-1)) = copies n r * (r * (n-r+1)) := by
  cases r with
  | zero => simp [ready]
  | succ r =>
    have h : (n-2).choose r * (n-1) = (n-1).choose r * (n-1-r) := by
      have h := Nat.choose_mul_succ_eq (n-2) r
      rw [show n-2+1=n-1 by omega] at h
      exact h
    have g : n * (n-1).choose r = n.choose r.succ * r.succ := by
      have g := Nat.succ_mul_choose_eq (n-1) r
      rw [show (n-1).succ=n by omega] at g
      exact g
    have c := copies_formula (show 2*r ≤ n-2 by omega)
    rw [show n-2-r+1=n-1-r by omega,show n-2-2*r+1=n-2*r.succ+1 by omega] at c
    have hc := copies_formula hr
    apply Nat.eq_of_mul_eq_mul_right (show 0 < n-1-r by omega)
    simp only [ready,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    calc
      _ = (copies (n-2) r * (n-1-r)) * (n-1) * n := by ring
      _ = ((n-2).choose r * (n-1)) * n * (n-2*r.succ+1) := by rw [c]; ring
      _ = (n * (n-1).choose r) * (n-2*r.succ+1) * (n-1-r) := by rw [h]; ring
      _ = (n.choose r.succ * (n-2*r.succ+1)) * r.succ * (n-1-r) := by rw [g]; ring
      _ = _ := by rw [← hc, Nat.succ_eq_add_one]; ring

theorem ratio_spin (hr : 2*r ≤ n) :
    4 * ready n r * (n * (n-1)) + copies n r * ((n-2*r)*(n-2*r+2)) =
      copies n r * (n*(n+2)) := by
  rw [mul_assoc,ratio hr]
  have h : 4 * (r * (n-r+1)) + (n-2*r)*(n-2*r+2) = n*(n+2) := by
    set k := n-2*r
    have eq : n-r = k+r := by omega
    rw [eq,show n=k+2*r by omega]
    ring
  rw [mul_left_comm 4,←mul_add,h]

theorem at_most_half (hn : 4 ≤ n) (hr : 2*r ≤ n) : 2*ready n r ≤ copies n r := by
  have h := ratio_spin hr
  have le : n*(n+2) ≤ 2*(n*(n-1)) := by
    rw [←mul_left_comm n]
    exact Nat.mul_le_mul_left _ (by omega)
  have hm := Nat.mul_le_mul_left (copies n r) le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n*(n-1) from Nat.mul_pos (by omega) (by omega))
  rw [mul_assoc]
  rw [mul_assoc 4] at h
  rw [mul_left_comm (copies n r) 2] at hm
  omega

end Distinctions.Observer.EncounterCycle
