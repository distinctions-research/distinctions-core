module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# The record outlet as a local involution

A fresh gap has two independently writable ends. A used gap has
one common value. This type records just the reachable arm patterns,
so the repeated-label invariant needs no separate hypothesis.
-/

namespace Distinctions.Observer.ReturnRoom.Outlet

inductive Gap
  | fresh (x y : Bool)
  | used (m : Bool)
  deriving DecidableEq

inductive Packet
  | empty | one | two | three | pair
  deriving DecidableEq

open Gap Packet

def emitted : Packet → ℕ
  | empty => 0
  | one => 1
  | two | pair => 2
  | three => 3

def wall (l r : Bool) := (l ^^ r).toNat

/-- Each fresh end and each wall binds one token. -/
def bound (l r : Bool) : Gap → ℕ
  | fresh x y => 2 + wall l x + wall y r
  | used x => wall l x + wall x r

def release (x y r : Bool) : Packet :=
  if x = y then two else if x = r then three else one

theorem fresh_bill (x y r : Bool) :
    emitted (release x y r) + wall x r = 2 + wall y r := by
  cases x <;> cases y <;> cases r <;> rfl

/-- `live = false` retains both walls. Returning tokens reverse the
emissions. Invalid return patterns are fixed. -/
def gate (live l r : Bool) : Gap × Packet → Gap × Packet
  | (fresh x y, empty) => (used x, release x y r)
  | (used x, empty) =>
    if l ≠ r then (used (!x), empty)
    else if live && x != l then (used l, pair) else (used x, empty)
  | (used x, one) => if x ≠ r then (fresh x r, empty) else (used x, one)
  | (used x, two) => (fresh x x, empty)
  | (used x, three) => if x = r then (fresh x (!r), empty) else (used x, three)
  | (used x, pair) =>
    if live && l == r && x == l then (used (!x), empty) else (used x, pair)
  | s => s

theorem reverses (live l r : Bool) : Function.Involutive (gate live l r) := by
  rintro ⟨⟨x,y⟩ | ⟨x⟩, p⟩
  · cases live <;> cases l <;> cases r <;> cases x <;> cases y <;> cases p <;> rfl
  · cases live <;> cases l <;> cases r <;> cases x <;> cases p <;> rfl

theorem conserved (live l r : Bool) (s : Gap × Packet) :
    let out := gate live l r s
    bound l r out.1 + emitted out.2 = bound l r s.1 + emitted s.2 := by
  obtain ⟨⟨x,y⟩ | ⟨x⟩, p⟩ := s
  · cases live <;> cases l <;> cases r <;> cases x <;> cases y <;> cases p <;> rfl
  · cases live <;> cases l <;> cases r <;> cases x <;> cases p <;> rfl

def flip : Gap → Gap
  | fresh x y => fresh (!x) (!y)
  | used m => used (!m)

/-- The outlet cannot distinguish an absolute sign convention, including
on a reverse passage with a packet. -/
theorem symmetric (live l r : Bool) (g : Gap) (p : Packet) :
    gate live (!l) (!r) (flip g, p) = Prod.map flip id (gate live l r (g, p)) := by
  cases g with
  | fresh x y =>
    cases live <;> cases l <;> cases r <;> cases x <;> cases y <;> cases p <;> rfl
  | used x => cases live <;> cases l <;> cases r <;> cases x <;> cases p <;> rfl

/-- A disagreement at a used gap detects precisely one incoming wall. -/
theorem discrepancy (l x r : Bool) : l ≠ r ↔ bound l r (used x) = 1 := by
  cases l <;> cases x <;> cases r <;> decide

theorem annihilation (live l x r : Bool) :
    (gate live l r (used x, empty)).2 = pair ↔
      live = true ∧ bound l r (used x) = 2 := by
  cases live <;> cases l <;> cases x <;> cases r <;> decide

/-- If the outlet is discarded, two distinct inputs become identical. -/
theorem loses_wall (x : Bool) :
    (gate true x x (used (!x), empty)).1 = (gate true x x (used x, empty)).1 ∧
    (gate true x x (used (!x), empty)).2 ≠ (gate true x x (used x, empty)).2 := by
  cases x <;> decide

end Distinctions.Observer.ReturnRoom.Outlet
