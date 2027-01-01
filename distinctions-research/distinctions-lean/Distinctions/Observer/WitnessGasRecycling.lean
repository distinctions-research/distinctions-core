module

public import Std

@[expose] public section

namespace Distinctions.Observer.WitnessGas

/-!
Elementary local identities for a reversible recycling gate. This file does not formalize
the network evolution, entropy claims, or the quantum tests.
-/
namespace Recycling

abbrev Triple := Bool × Bool × Bool

def encounter (mode : Bool) (s : Triple) : Triple :=
  let (a,b,c) := s
  let z := c ^^ (mode && a)
  (z, a ^^ b ^^ z, a)

def undo (mode : Bool) (s : Triple) : Triple :=
  let (u,v,w) := s
  (w, u ^^ v ^^ w, u ^^ (mode && w))

theorem left_inverse (mode : Bool) (s : Triple) :
    undo mode (encounter mode s) = s := by
  obtain ⟨a,b,c⟩ := s
  cases mode <;> cases a <;> cases b <;> cases c <;> rfl

theorem right_inverse (mode : Bool) (s : Triple) :
    encounter mode (undo mode s) = s := by
  obtain ⟨a,b,c⟩ := s
  cases mode <;> cases a <;> cases b <;> cases c <;> rfl

theorem shared (mode a c : Bool) :
    encounter mode (a,a,c) = (c ^^ (mode && a), c ^^ (mode && a), a) := by
  cases a <;> cases c <;> cases mode <;> rfl

theorem discrepancy (mode a b c : Bool) :
    ((encounter mode (a,b,c)).1 ^^ (encounter mode (a,b,c)).2.1) = (a ^^ b) := by
  cases mode <;> cases a <;> cases b <;> cases c <;> rfl

theorem intervening (mode a b c : Bool) :
    (encounter mode (a,b,!c)).1 = (!(encounter mode (a,b,c)).1) ∧
    (encounter mode (a,b,!c)).2.1 = (!(encounter mode (a,b,c)).2.1) ∧
    (encounter mode (a,b,!c)).2.2 = (encounter mode (a,b,c)).2.2 := by
  cases mode <;> cases a <;> cases b <;> cases c <;> decide

/-- With all retained values fixed, a separating outgoing bit can only
be the expired bit up to a fixed mask. -/
theorem compelled_mask (out : Bool → Bool) (separates : out false ≠ out true) :
    ∀ x, out x = (x ^^ out false) := by
  intro x
  cases h : out false <;> cases k : out true <;> cases x <;>
    simp_all

def route (p q : Bool) (w : Bool × Bool) := if p ^^ q then w.swap else w

theorem route_undo (p q : Bool) (w : Bool × Bool) :
    route p q (route p q w) = w := by
  obtain ⟨x,y⟩ := w
  cases p <;> cases q <;> rfl

theorem cross_frame (a b next : Bool) :
    ((a ^^ b ^^ next) ^^ next) = (a ^^ b) := by
  cases a <;> cases b <;> cases next <;> rfl

end Recycling

end Distinctions.Observer.WitnessGas
