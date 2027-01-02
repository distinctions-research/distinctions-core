module

public import Std

@[expose] public section

/-! Commutative ring algebra for a signed contact. Values v in the list have
already been multiplied by their bond signs. No physical assumptions. -/
namespace SignedContact
variable {A : Type} [Lean.Grind.CommRing A]

theorem bond (u v s : A) (hs : s = 1 ∨ s = -1) :
    u^2 - v^2 + (u-s*v)^2 = 2*u*(u-s*v) := by
  rcases hs with rfl|rfl <;> grind

def imbalance (u : A) (l : List A) : A :=
  (l.map (fun v => u - v)).sum

def rise (u : A) (l : List A) : A :=
  (l.map (fun v => v^2 - u^2)).sum

def squares (u : A) (l : List A) : A :=
  (l.map (fun v => (u - v)^2)).sum

theorem identity (u : A) (l : List A) :
    rise u l + 2*u*imbalance u l = squares u l := by
  induction l with
  | nil => simp [rise,squares,imbalance] <;> grind
  | cons v vs ih =>
    have hr : rise u (v::vs) = (v^2-u^2) + rise u vs := by simp [rise]
    have hi : imbalance u (v::vs) = (u-v) + imbalance u vs := by simp [imbalance]
    have hq : squares u (v::vs) = (u-v)^2 + squares u vs := by simp [squares]
    rw [hr, hi, hq]
    grind

theorem harmonic (u : A) (l : List A) (h : imbalance u l = 0) :
    rise u l = squares u l := by
  have h0 := identity u l
  rw [h] at h0
  grind

example (u : Int) (l : List Int) (h : imbalance u l = 0) : rise u l = squares u l := harmonic u l h
example (u : Rat) (l : List Rat) (h : imbalance u l = 0) : rise u l = squares u l := harmonic u l h

#print axioms bond
#print axioms identity
#print axioms harmonic

end SignedContact
