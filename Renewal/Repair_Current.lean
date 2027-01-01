module

public import Std

@[expose] public section

/- Exact local lemmas for Where the Entropy Goes.
   Lean 4.19.0, no project dependencies. This does not formalize the entropy bounds. -/
namespace RepairCurrent
inductive Mark where | u | n | r deriving DecidableEq, Repr
open Mark

def outer : Bool → Mark → Mark
  | false, s => s
  | true, u => r
  | true, r => u
  | true, n => n
def middle : Bool → Mark → Mark
  | false, u => u
  | false, n => r
  | false, r => n
  | true, u => n
  | true, n => u
  | true, r => r

def audit (a b c : Bool) (m : Mark) := outer c (middle b (outer a m))

theorem inverse (a b c : Bool) (m : Mark) : audit c b a (audit a b c m) = m := by
  cases a <;> cases b <;> cases c <;> cases m <;> rfl

theorem allPaths (a b c : Bool) :
    audit a b c u = (if a != b then n else if b != c then r else u) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem uniqueStart (m : Mark) :
    (∀ a b c : Bool, (audit a b c m = r ↔ a = b ∧ b ≠ c)) ↔ m = u := by
  cases m <;> decide

def visit (k z c : Bool) := (!z, (c ^^ z) ^^ k)
theorem twoVisits (k z c : Bool) :
    let a := visit k z c
    visit k a.1 a.2 = (z, !c) := by
  cases k <;> cases z <;> cases c <;> rfl

def shared (k z a b : Bool) :=
  let x := visit k z a
  let y := visit k x.1 b
  let x' := visit k y.1 x.2
  let y' := visit k x'.1 y.2
  (y'.1,x'.2,y'.2)

theorem contention (k z a b : Bool) : shared k z a b = (z,a,b) := by
  cases k <;> cases z <;> cases a <;> cases b <;> rfl

def turn (d : Bool) (m : Mark) := audit false (!d) true m
theorem nominal (a d : Bool) (m : Mark) :
    audit a (a ^^ (!d)) (!a) m = turn d m := by
  cases a <;> cases d <;> cases m <;> rfl

theorem reversed (d : Bool) (m : Mark) : turn (!d) (turn d m) = m := by
  cases d <;> cases m <;> rfl

theorem third (d : Bool) (m : Mark) : turn d (turn d (turn d m)) = m := by
  cases d <;> cases m <;> rfl

def seed (d plus : Bool) : Mark := if plus then u else turn (!d) u

theorem valid (d : Bool) (m : Mark) :
    (m = u ∨ turn d m = u) ↔ ∃ plus : Bool, m = seed d plus := by
  cases d <;> cases m <;> decide

def tag (p : Bool) (m : Mark) := p ^^ (m == r)
def service (d plus p : Bool) :=
  tag (tag p (seed d plus)) (turn d (seed d plus))

theorem parity (d a b p q : Bool) :
    ((service d a p ^^ service d b q) = (p ^^ q)) ↔ a = b := by
  cases d <;> cases a <;> cases b <;> cases p <;> cases q <;> decide

def gap (d e a b w : Bool) :=
  (w ^^ (turn d (seed d a) == u)) ^^ (seed e b == u)

theorem gapLaw (d e a b w : Bool) : gap d e a b w = (!w) ↔ a = b := by
  cases d <;> cases e <;> cases a <;> cases b <;> cases w <;> decide

theorem connected (d a b w p q : Nat → Bool)
    (work : ∀ i, (service (d i) (a i) (p i) ^^ service (d i) (b i) (q i)) = (p i ^^ q i))
    (maintain : ∀ i, gap (d i) (d (i+1)) (a i) (a (i+1)) (w i) = !(w i)) :
    ∀ i, a i = a 0 ∧ b i = a 0 := by
  intro i
  have h : a i = a 0 := by
    induction i with
    | zero => rfl
    | succ j ih => exact ((gapLaw ..).mp (maintain j)).symm.trans ih
  exact ⟨h, ((parity ..).mp (work i)).symm.trans h⟩

def cold : Mark → Int | u => 1 | n => 2 | r => 2

theorem energy (d a : Bool) :
    cold (turn d (seed d a)) - cold (seed d a) = (if a then 1 else -1) := by
  cases d <;> cases a <;> rfl
end RepairCurrent
