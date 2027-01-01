module

public import Std

@[expose] public section

/-!
# Reunions in material order

Track the same two jobs throughout, even after a central pass exchanges
their spatial positions. A state keeps both absolute marks and both
Pauli words. This avoids identifying a restored channel with a restored
material mark. Counts below are counts of sequences of flank differences.
-/

namespace Distinctions.Observer.Lost.Gas

abbrev Mark := Fin 4

def add (x y : Mark) : Mark := Fin.ofNat' 4 (Nat.xor x.val y.val)
local infixl:65 " ⊞ " => add

def alpha (x : Mark) : Mark :=
  if x = 0 then 0 else if x = 1 then 2 else if x = 2 then 3 else 1

def low (a : Mark) : Bool := decide (a.val < 2)

def turn (a d : Mark) : Bool := decide (d = 1 ∨ d = 2 ∨ (d = 0 ∧ a.val < 2))

theorem cancel : ∀ x y : Mark, x ⊞ y ⊞ y = x := by decide
theorem commute : ∀ x y z : Mark, x ⊞ y ⊞ z = x ⊞ z ⊞ y := by decide
theorem group : ∀ x y z : Mark, x ⊞ y ⊞ z = x ⊞ (y ⊞ z) := by decide
theorem self : ∀ x : Mark, x ⊞ x = 0 := by decide
theorem zero : ∀ x : Mark, x ⊞ 0 = x := by decide
theorem diff : ∀ a b x : Mark, (a ⊞ x) ⊞ (b ⊞ x) = a ⊞ b := by decide

structure State where
  a : Mark
  b : Mark
  p : Mark
  q : Mark
  deriving DecidableEq, Repr

abbrev Flanks := Mark × Mark

def start (g a : Mark) : State := ⟨a,a ⊞ g,0,0⟩

def gap (x : State) := x.a ⊞ x.b

/-- A pass changes which outgoing port carries the first job. For equal
marks this makes no difference. Only difference 3 adds the extra offset. -/
def write (d : Mark) := alpha d ⊞ (if d = 3 then 3 else 0)

theorem material : ∀ a b : Mark,
    let d := a ⊞ b
    ((if turn a d then a else b) ⊞ alpha d,
     (if turn a d then b else a) ⊞ alpha d) = (a ⊞ write d,b ⊞ write d) := by decide

def center (x : State) : State :=
  let d := gap x
  ⟨x.a ⊞ write d,x.b ⊞ write d,x.p ⊞ d,x.q ⊞ d⟩

def allowed (x : State) (f : Flanks) : Bool :=
  turn x.a f.1 && turn x.b f.2

def side (x : State) (f : Flanks) : State :=
  ⟨x.a ⊞ alpha f.1,x.b ⊞ alpha f.2,x.p ⊞ f.1,x.q ⊞ f.2⟩

def meet (x : State) (f : Flanks) := allowed (center x) f

def step (x : State) (f : Flanks) := side (center x) f

def channels (x : State) : Bool := decide (x.p = 0 ∧ x.q = 0)

theorem center_gap (x : State) : gap (center x) = gap x := diff _ _ _

theorem center_twice (x : State) : center (center x) = x := by
  unfold center
  simp only [gap,diff,cancel]

theorem side_twice (x : State) (f : Flanks) : side (side x f) f = x := by
  simp only [side,cancel]

theorem side_allowed (x : State) (f : Flanks) : allowed (side x f) f = allowed x f := by
  have h : ∀ a d : Mark, turn (a ⊞ alpha d) d = turn a d := by decide
  simp only [allowed,side,h]

/-- The original difference is recoverable even on a partially restored run. -/
def relation (x : State) : Mark := gap x ⊞ alpha (x.p ⊞ x.q)

theorem preserved (x : State) (f : Flanks) : relation (step x f) = relation x := by
  have medial : ∀ a b u v : Mark, (a ⊞ u) ⊞ (b ⊞ v) = (a ⊞ b) ⊞ (u ⊞ v) := by decide
  have linear : ∀ a b : Mark, alpha (a ⊞ b) = alpha a ⊞ alpha b := by decide
  change relation (side (center x) f) = _
  unfold relation gap side center
  dsimp only
  rw [medial,medial (x.p ⊞ _) (x.q ⊞ _),diff,diff,linear (x.p ⊞ x.q),
    linear f.1 f.2,diff]

def run (x : State) : List Flanks → State
  | [] => x
  | f::fs => run (step x f) fs

theorem relation_run (x : State) (fs : List Flanks) :
    relation (run x fs) = relation x := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => rw [run,ih,preserved]

theorem restored_gap (g a : Mark) (fs : List Flanks)
    (ok : channels (run (start g a) fs)) : gap (run (start g a) fs) = g := by
  have r := relation_run (start g a) fs
  have h := of_decide_eq_true ok
  unfold relation at r
  rw [h.1,h.2,show alpha (0 ⊞ 0) = 0 by rfl,zero] at r
  exact r.trans ((show ∀ a g : Mark, relation (start g a) = g by decide) _ _)

end Distinctions.Observer.Lost.Gas
