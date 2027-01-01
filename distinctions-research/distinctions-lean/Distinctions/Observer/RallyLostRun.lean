module

public import Distinctions.Observer.RallyLostThird

@[expose] public section

/-!
# How many consecutive reunions?

The transfer counts the sixteen possible flank pairs at a single cut.
A fourth-order relation on its first five survival columns propagates
to all lengths by linearity. A second certificate gives the mean with
a geometric bound on the error at every finite horizon.
-/

namespace Distinctions.Observer.Lost.Gas

def transfer (v : State → Nat) (x : State) :=
  four fun u => four fun w => if meet x (u,w) then v (step x (u,w)) else 0

def propagate (v : State → Nat) : Nat → State → Nat
  | 0 => v
  | n+1 => transfer (propagate v n)

def survival := propagate (fun _ => 1)

/-- Four classes suffice to evaluate the initial columns. -/
def column (a b c d : Nat) (x : State) :=
  if gap x = 0 then (if low x.a then a else b)
  else if gap x = 1 then (if low x.a then b else c) else d

def one := column 9 4 9 6
def two := column 59 26 54 37
def third := column 367 170 334 233
def fourth := column 2307 1074 2110 1469

theorem initial_columns (x : State) :
    transfer (fun _ => 1) x = one x ∧ transfer one x = two x ∧
    transfer two x = third x ∧ transfer third x = fourth x := by
  have h : ∀ a b : Mark, let x : State := ⟨a,b,0,0⟩
      transfer (fun _ => 1) x = one x ∧ transfer one x = two x ∧
      transfer two x = third x ∧ transfer third x = fourth x := by decide
  exact h x.a x.b

theorem columns : survival 1 = one ∧ survival 2 = two ∧
    survival 3 = third ∧ survival 4 = fourth := by
  have a : survival 1 = one := funext fun x => (initial_columns x).1
  have s (n : Nat) : survival (n+1) = transfer (survival n) := rfl
  have b : survival 2 = two := by rw [s 1,a]; exact funext fun x => (initial_columns x).2.1
  have c : survival 3 = third := by rw [s 2,b]; exact funext fun x => (initial_columns x).2.2.1
  have d : survival 4 = fourth := by rw [s 3,c]; exact funext fun x => (initial_columns x).2.2.2
  exact ⟨a,b,c,d⟩

def balance (a b c d e : Nat) := a + 20*c + 32*e = 9*b + 24*d

theorem balance_four (a b c d e : Mark → Nat)
    (h : ∀ i, balance (a i) (b i) (c i) (d i) (e i)) :
    balance (four a) (four b) (four c) (four d) (four e) := by
  unfold balance at *
  unfold four
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega

theorem balance_transfer (a b c d e : State → Nat)
    (h : ∀ i, balance (a i) (b i) (c i) (d i) (e i)) (x : State) :
    balance (transfer a x) (transfer b x) (transfer c x) (transfer d x) (transfer e x) := by
  unfold transfer
  apply balance_four
  intro u
  apply balance_four
  intro v
  split
  · exact h _
  · rfl

/-- For every incoming state, multiplication by the quartic denominator
annihilates all survival coefficients of degree at least four. -/
theorem recurrence (n : Nat) (x : State) :
    balance (survival (n+4) x) (survival (n+3) x) (survival (n+2) x)
      (survival (n+1) x) (survival n x) := by
  induction n generalizing x with
  | zero =>
    rw [columns.1,columns.2.1,columns.2.2.1,columns.2.2.2]
    change balance (fourth x) (third x) (two x) (one x) 1
    unfold fourth third two one column
    split <;> split <;> first | rfl | split <;> rfl
  | succ n ih =>
    exact balance_transfer (survival (n+4)) (survival (n+3)) (survival (n+2))
      (survival (n+1)) (survival n) ih x

def tails (g : Mark) (n : Nat) := four fun a => survival n (start g a)

/-- The survival fraction is `tails g n / (4 * 16^n)`. -/
theorem tails_recurrence (g : Mark) (n : Nat) :
    balance (tails g (n+4)) (tails g (n+3)) (tails g (n+2)) (tails g (n+1)) (tails g n) := by
  unfold tails
  exact balance_four _ _ _ _ _ fun i => recurrence n (start g i)

theorem seeds :
    (tails 1 0,tails 1 1,tails 1 2,tails 1 3) = (4,26,160,1008) ∧
    (tails 2 0,tails 2 1,tails 2 2,tails 2 3) = (4,24,148,932) := by
  unfold tails
  rw [columns.1,columns.2.1,columns.2.2.1]
  exact ⟨rfl,rfl⟩

end Distinctions.Observer.Lost.Gas
