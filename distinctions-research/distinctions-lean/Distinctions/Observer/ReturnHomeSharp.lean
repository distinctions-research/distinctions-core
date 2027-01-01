module

public import Distinctions.Observer.ReturnHomeOrbit

@[expose] public section

/-!
# One changed bit attains the period bound at every circumference

The defect tells when the bit is visiting site zero. The first word there
integrates those visits by XOR. Its value rules out a premature return.
-/
namespace Distinctions.Observer.ReturnHome.Orbit
local infixl:65 " ⊞ " => add

variable (N : Nat)

def watch (t : Nat) := (propagate (pulse N) 0 t).1.1
def hit (t : Nat) := defect (propagate (pulse N) 0 t)

theorem hit_four (k : Nat) :
    hit N (4*k) = (decide (2*k % N = 0), false) := by
  unfold hit
  rw [← Nat.zero_add (4*k), fault, Nat.zero_add, propagate]
  exact add_zero _

theorem hit_two (k : Nat) :
    hit N (4*k+2) = (false, decide ((2*k+1) % N = 0)) := by
  unfold hit
  rw [defect_travels, ← Nat.zero_add (4*k), fault, Nat.add_comm 1 (2*k), propagate]
  exact congrArg S (add_zero _)

theorem hit_odd (k : Nat) : hit N (2*k+1) = zero := by
  suffices ∀ i, defect (propagate (pulse N) i (2*k+1)) = zero from this 0
  intro i
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, defect_travels, ih, S_zero]

theorem no_key (i n : Nat) : minusKey (propagate (pulse N) i n).2 = zero := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [propagate]
    dsimp only
    rw [minus_swapped, ih, S_zero]

theorem integrate (n : Nat) : watch N (n+1) = watch N n ⊞ hit N n := by
  let t := propagate (pulse N) 0 n
  change t.2.2 = t.1.1 ⊞ (t.1.1 ⊞ t.2.1)
  rw [cancel]
  have h : t.2.2 ⊞ t.2.1 = zero := no_key N 0 n
  have e := congrArg (add t.2.1) h
  simpa using e

theorem absent (k : Nat) (h : k % N ≠ 0) : hit N (2*k) = zero := by
  by_cases u : k%2 = 0
  · rw [show 2*k = 4*(k/2) by omega, hit_four, show 2*(k/2) = k by omega]
    simp [h, zero]
  · rw [show 2*k = 4*(k/2)+2 by omega, hit_two, show 2*(k/2)+1 = k by omega]
    simp [h, zero]

theorem quiet (a k : Nat) (h : ∀ j, a < j → j < a+k → j % N ≠ 0) (pos : 0 < k) :
    watch N (2*(a+k)) = watch N (2*a+1) := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [show 2*(a+(k+1)) = 2*(a+k)+1+1 by omega, integrate, hit_odd, add_zero]
    by_cases z : k = 0
    · subst k; rfl
    rw [integrate, absent N (a+k) (h _ (by omega) (by omega)), add_zero]
    exact ih (fun j h₁ h₂ => h j h₁ (by omega)) (by omega)

variable {N} (pos : 0 < N)
include pos

theorem first : watch N (2*N) = zero := by
  have h := quiet N 0 N (fun j a b => by rw [Nat.mod_eq_of_lt (by omega)]; omega) pos
  rw [Nat.zero_add] at h
  exact h

theorem second (odd : N % 2 = 1) : watch N (4*N) = (false,true) := by
  have h := quiet N N N (fun j a b => by
    rw [Nat.mod_eq_sub_mod (Nat.le_of_lt a), Nat.mod_eq_of_lt (by omega)]; omega) pos
  rw [show 4*N = 2*(N+N) by omega, h, integrate, first pos, zero_add,
    show 2*N = 4*(N/2)+2 by omega, hit_two, show 2*(N/2)+1 = N by omega]
  simp

omit pos in
theorem possible {t : Nat} (eq : propagate (pulse N) 0 t = pulse N 0) :
    ∃ k, t = 4*k ∧ 2*k % N = 0 := by
  have h : (hit N t).1 = true := by
    rw [hit, eq]
    simp [pulse, defect, zero, add]
  by_cases u : t%2 = 1
  · rw [show t = 2*(t/2)+1 by omega, hit_odd] at h
    contradiction
  by_cases v : t%4 = 2
  · rw [show t = 4*(t/4)+2 by omega, hit_two] at h
    contradiction
  refine ⟨t/4, by omega, ?_⟩
  rw [show t = 4*(t/4) by omega, hit_four] at h
  exact of_decide_eq_true h

theorem least {t : Nat} (early : 0 < t) (eq : propagate (pulse N) 0 t = pulse N 0) :
    (if N%2 = 0 then 4*N else 8*N) ≤ t := by
  obtain ⟨k,rfl,div⟩ := possible eq
  have a : watch N (4*k) = (true,false) := by
    rw [watch, eq]
    simp [pulse]
  apply Classical.byContradiction
  intro bad
  have m : 2*k = N ∨ 2*k = 2*N ∨ 2*k = 3*N := by
    have small : 2*k < 4*N := by split at bad <;> omega
    obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero div
    have less : j < 4 := by
      apply Nat.lt_of_not_le
      intro h
      have := Nat.mul_le_mul_left N h
      rw [Nat.mul_comm N 4] at this
      omega
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;> omega
  split at bad
  · rw [show 4*k = 2*N by omega, first pos] at a
    contradiction
  · rw [show 4*k = 4*N by omega, second pos (by omega)] at a
    contradiction

/-- Exact worst-case return depth. A single bit attains the bound, even
when the observer compares only the complete pair at the launch site. -/
theorem sharp :
    let d := if N%2 = 0 then 4*N else 8*N
    (∀ B : Nat → State, (∀ i, B (i+N) = B i) →
      ∀ i n, propagate B i (n+d) = propagate B i n) ∧
    (∀ t, 0 < t → t < d → propagate (pulse N) 0 t ≠ pulse N 0) := by
  refine ⟨fun B h i n => ?_, fun t ht lt e => Nat.not_le_of_gt lt (least pos ht e)⟩
  split
  · exact four B h ⟨N/2, by omega⟩ i n
  · exact eight B h i n

end Distinctions.Observer.ReturnHome.Orbit
