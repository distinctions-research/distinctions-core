module

public import Spacetime.Growth

@[expose] public section

/-! Local identities for the supply construction. The commutator positions are
a,b,c,h,j. Controls are external and restored, as in Router.controlled_cycle.
The entropy and counting proofs are in the paper. -/
namespace Formation.Bath
open Formation.Router Formation.Growth

abbrev Five (C : Type) := C × C × C × C × C
variable {C : Type}

def left (p : Bool) (x : Five C) : Five C :=
  let (a,b,c,h,j) := x
  if p then (h,b,a,c,j) else x

def undoLeft (p : Bool) (x : Five C) : Five C :=
  let (a,b,c,h,j) := x
  if p then (c,b,h,a,j) else x

def right (p : Bool) (x : Five C) : Five C :=
  let (a,b,c,h,j) := x
  if p then (a,j,b,h,c) else x

def undoRight (p : Bool) (x : Five C) : Five C :=
  let (a,b,c,h,j) := x
  if p then (a,c,j,h,b) else x

theorem commutator (p q : Bool) (a b c h j : C) :
    undoRight q (undoLeft p (right q (left p (a,b,c,h,j)))) =
      if p && q then (b,c,a,h,j) else (a,b,c,h,j) := by
  cases p <;> cases q <;> rfl

def dbl (x : C × C × C × C) : C × C × C × C :=
  let (a,b,c,d) := x
  let (a,b,c) := (b,c,a)
  let (a,d,c) := (d,c,a)
  (a,b,c,d)

theorem two_swaps (a b c d : C) : dbl (a,b,c,d) = (d,c,b,a) := rfl

variable [DecidableEq C]
def orientation (x : C × C × C) : Option Bool :=
  let (a,b,c) := x
  if a = b ∧ a ≠ c then some false
  else if a = c ∧ a ≠ b then some true else none

def switch (x : C × C × C) : C × C × C :=
  (x.1,x.2.2,x.2.1)

theorem switch_orientation (t : C × C × C) :
    orientation (switch t) = (orientation t).map Bool.not := by
  rcases t with ⟨a,b,c⟩
  by_cases h : a = b <;> by_cases g : a = c <;> simp [switch,orientation,h,g] <;> grind

def firstFlag : List (C × C × C) → Option Bool
  | [] => none
  | x :: xs => match orientation x with
    | some b => some b
    | none => firstFlag xs

theorem first_flip (xs : List (C × C × C)) :
    firstFlag (xs.map switch) = (firstFlag xs).map Bool.not := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, firstFlag, switch_orientation, ih]
    cases orientation x <;> rfl

def useBath (u v z w : Fin 4) (xs : List (Fin 4 × Fin 4 × Fin 4)) :=
  let ys := if u ≠ v ∧ z = w then xs.map switch else xs
  if firstFlag ys = some true then scatter (u,v,z) else (u,v,z)

theorem bath_correct (u v z w : Fin 4) (xs : List (Fin 4 × Fin 4 × Fin 4))
    (fresh : firstFlag xs = some false) :
    useBath u v z w xs = hit u v z w := by
  by_cases g : u ≠ v ∧ z = w <;> simp [useBath,hit,g,first_flip,fresh]

theorem merge (a b : Fin 4) (h : a ≠ b) :
    hit a b a a = hit b a b a := by
  simp [hit,scatter,h,Ne.symm h]

end Formation.Bath
