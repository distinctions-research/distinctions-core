module

public import Distinctions.Observer.RallyLostRun

@[expose] public section

/-!
# A certified mean with finite-horizon error bars

Use 1045 as the common denominator of the state potentials. The finite
accounting is integral throughout. Dividing the remainder bound by
1045·16ⁿ gives at most (983/1045)·(9/16)ⁿ after n trials.
-/

namespace Distinctions.Observer.Lost.Gas

def value := column 983 439 949 641

theorem bellman (x : State) :
    16 * value x = transfer (fun y => 1045 + value y) x := by
  have h : ∀ a b : Mark, let x : State := ⟨a,b,0,0⟩
      16 * value x = transfer (fun y => 1045 + value y) x := by decide
  exact h x.a x.b

theorem four_linear (a b c : Mark → Nat)
    (h : ∀ i, 16*a i = b i + 1045*c i) :
    16*four a = four b + 1045*four c := by
  unfold four
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega

theorem transfer_linear (a b c : State → Nat)
    (h : ∀ i, 16*a i = b i + 1045*c i) (x : State) :
    16*transfer a x = transfer b x + 1045*transfer c x := by
  unfold transfer
  apply four_linear
  intro u
  apply four_linear
  intro v
  split
  · exact h _
  · rfl

theorem advance (n : Nat) (x : State) :
    16 * propagate value n x = propagate value (n+1) x + 1045 * survival (n+1) x := by
  induction n generalizing x with
  | zero =>
    change 16 * value x = transfer value x + 1045 * transfer (fun _ => 1) x
    rw [bellman]
    have h (a b c : Mark → Nat) (e : ∀ i, a i = b i + 1045*c i) :
        four a = four b + 1045*four c := by
      simp only [four,e]
      omega
    unfold transfer
    apply h
    intro u
    apply h
    intro v
    split
    · exact Nat.add_comm 1045 _
    · rfl
  | succ n ih =>
    exact transfer_linear (propagate value n) (propagate value (n+1)) (survival (n+1)) ih x

/-- Sum of positive tails through n, with common denominator 16ⁿ. -/
def earned : Nat → State → Nat
  | 0, _ => 0
  | n+1, x => 16*earned n x + survival (n+1) x

theorem telescope (n : Nat) (x : State) :
    16^n * value x = 1045 * earned n x + propagate value n x := by
  induction n with
  | zero => simp [earned,propagate]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm (16^n) 16, Nat.mul_assoc,ih,earned]
    have := advance n x
    omega

theorem four_bound (a b : Mark → Nat) (k : Nat) (h : ∀ i, a i ≤ k*b i) :
    four a ≤ k*four b := by
  simp only [four,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)

theorem step_bound (v : State → Nat) (k : Nat) (h : ∀ i, v i ≤ k) (x : State) :
    transfer v x ≤ k*9 := by
  have row : legalCount x ≤ 9 := by
    rw [weighted]
    unfold weight choices
    split <;> split <;> decide
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left k row)
  unfold transfer legalCount
  apply four_bound
  intro u
  apply four_bound
  intro w
  split
  · rw [Nat.mul_one]; exact h _
  · exact Nat.zero_le _

theorem remainder (n : Nat) (x : State) : propagate value n x ≤ 983 * 9^n := by
  induction n generalizing x with
  | zero =>
    change value x ≤ 983 * 9^0
    unfold value column
    split <;> split <;> first | decide | split <;> decide
  | succ n ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact step_bound (propagate value n) _ ih x

def sumEarned (g : Mark) (n : Nat) := four fun i => earned n (start g i)

theorem mean_bound (g : Mark) (n : Nat) (m : Nat)
    (e : four (fun i => value (start g i)) = 4*m) :
    1045 * sumEarned g n ≤ 4*m*16^n ∧
    4*m*16^n ≤ 1045 * sumEarned g n + 4*983*9^n := by
  have bounds (i : Mark) := remainder n (start g i)
  rw [← e,Nat.mul_comm _ (16^n)]
  unfold sumEarned four
  simp only [Nat.mul_add,telescope]
  have := bounds 0
  have := bounds 1
  have := bounds 2
  have := bounds 3
  omega

/-- For uniform initial marks, the mean completed returns truncated at
n approaches 694/1045 or 641/1045, respectively. -/
theorem means (n : Nat) :
    (1045 * sumEarned 1 n ≤ 4*694*16^n ∧
      4*694*16^n ≤ 1045 * sumEarned 1 n + 4*983*9^n) ∧
    (1045 * sumEarned 2 n ≤ 4*641*16^n ∧
      4*641*16^n ≤ 1045 * sumEarned 2 n + 4*983*9^n) :=
  ⟨mean_bound 1 n 694 rfl,mean_bound 2 n 641 rfl⟩

end Distinctions.Observer.Lost.Gas
