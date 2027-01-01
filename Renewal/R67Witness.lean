module

public import R67Orbit

@[expose] public section
namespace R67

/-- The four local exclusions only mention neighbours of the missing claim. -/
def hasReturned (N s r : Nat) : Prop :=
  matching N s r 1 ≠ 1 ∧ matching N s r (N-1) ≠ N-1 ∧
  matching N s r 1 ≠ 0 ∧ matching N s r (N-1) ≠ 0

def atDoor (N s r : Nat) : Prop := hasReturned N s r ∧ vacancy N s r = 0

private theorem cutmod (a n : Nat) (h : a < 2*n) :
    a % n = if a < n then a else a-n := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem neighbour_certificate {N s r : Nat} (hN : 3 ≤ N)
    (hs : s < N) (hr : r < N-1) :
    hasReturned N s r ↔ 0 < s ∧ s < N-1 ∧ (s ≠ 1 ∨ r ≠ 0) := by
  unfold hasReturned matching
  rw [ite_eq_right (show ¬ 1+r ≥ N from by omega)]
  split <;> rw [cutmod _ N (by omega), cutmod _ N (by omega)] <;>
    split <;> split <;> omega

theorem distance_certificate {N s r : Nat} (hN : 3 ≤ N)
    (hs : s < N) (hr : r < N-1) :
    hasReturned N s r ↔ N ≤ s*(N-1)+r ∧ s*(N-1)+r+N ≤ orbitLength N := by
  rw [neighbour_certificate hN hs hr]
  unfold orbitLength
  have down : N ≤ s*(N-1)+r ↔ 0 < s ∧ (s ≠ 1 ∨ r ≠ 0) := by
    by_cases a : s = 0
    · subst s; simp; omega
    by_cases b : s = 1
    · subst s; simp; omega
    have c := Nat.mul_le_mul_right (N-1) (show 2 ≤ s by omega)
    omega
  rw [down]
  by_cases b : s < N-1
  · have c := Nat.mul_le_mul_right (N-1) (show s + 2 ≤ N by omega)
    rw [Nat.add_mul] at c
    omega
  · have c := Nat.mul_le_mul_right (N-1) (show N ≤ s+1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at c
    omega

theorem recurring_pulse {N s r : Nat} (hN : 3 ≤ N)
    (hs : s < N) (hr : r < N-1) :
    atDoor N s r ↔ s = r ∧ 0 < s := by
  unfold atDoor vacancy
  rw [neighbour_certificate hN hs hr, cutmod _ N (by omega)]
  split <;> omega

theorem pulse_lap {N s r : Nat} (hN : 3 ≤ N)
    (hs : s < N) (hr : r < N-1) (h : atDoor N s r) :
    0 < s ∧ s < N-1 ∧ s*(N-1)+r = s*N := by
  obtain ⟨e,g⟩ := (recurring_pulse hN hs hr).mp h
  subst r
  refine ⟨g,hr,?_⟩
  calc
    _ = s*((N-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = s*N := by rw [Nat.sub_add_cancel (by omega)]
end R67
