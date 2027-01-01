module

public import Std

@[expose] public section

/-!
Finite logical skeleton only. No formalization here of entropy, real
inequalities, the concentration argument or Hamiltonian dynamics.
-/
namespace Distinctions.Observer.ReturnHandoff
def good (m n : Bool) : Prop := ¬(m = true ∧ n = true)

theorem forbidden (p f y : Bool) :
    (y = p ∨ y = f) ↔ good (y ^^ p) (y ^^ f) := by
  unfold good
  cases p <;> cases f <;> cases y <;> decide

theorem invert (p f y : Bool) :
    ((y ^^ p) ^^ (y ^^ f)) = (p ^^ f) := by
  cases p <;> cases f <;> cases y <;> decide

theorem job (x a b : Bool) : ((x ^^ a) ^^ b) = x ↔ a = b := by
  cases x <;> cases a <;> cases b <;> decide

theorem middle (a b c d m : Bool) :
    (((m ^^ a) ^^ b) ^^ c) ^^ d = m ^^ ((a ^^ b) ^^ (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases m <;> decide

/-- k is twice the count of conflicts. u,v count conflicts resolved to the
right. d bounds the number of different reports. The real entropy bound
producing these strict inequalities is an external premise. -/
theorem edge (k u v d : Nat)
   (low : 4*u+2*d < k) (high : k+2*d < 4*v)
   (same : v ≤ u + d) : False := by omega

def allowed (a b : Bool) : Nat := if a && b then 0 else 1
def ways : Nat → Bool → Nat
| 0, _ => 1
| n+1, a => allowed a false * ways n false + allowed a true * ways n true

theorem fib (n : Nat) : ways (n+2) false = ways (n+1) false + ways n false := by
  simp [ways, allowed]

theorem flips (n : Nat) : ways (n+1) true = ways n false := by
  simp [ways, allowed]
end Distinctions.Observer.ReturnHandoff
