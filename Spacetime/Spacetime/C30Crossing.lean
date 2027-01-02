module

public import Std

@[expose] public section

/-!
C30 / Wave §§01–04. Gaussian-integer amplitudes for the exact crossing.

The numerator K0 = Z ⊗ I + Y ⊗ X is used throughout. Each side of the
service law has one common factor 1/√2 suppressed. The equations hold for
an arbitrary amplitude array, so they include every basis column. The
extension to complex linear maps and arbitrary spectator systems is the
usual linear extension of these columns. Here we formalize the finite
coefficient identities, independently of the spatial scattering argument.
-/
namespace Crossing

abbrev Gaussian := Int × Int
abbrev Three := Bool → Bool → Bool → Gaussian

def signBit (b : Bool) (x : Gaussian) : Gaussian :=
  if b then (-x.1, -x.2) else x

def mix (b : Bool) (x y : Gaussian) : Gaussian :=
  signBit b (x.1 + y.2, x.2 - y.1)

def sq (x : Gaussian) : Int := x.1 ^ 2 + x.2 ^ 2

theorem norm_pair (b : Bool) (x y : Gaussian) :
    sq (mix b x y) + sq (mix (!b) y x) = 2 * (sq x + sq y) := by
  cases b <;> simp [sq, mix, signBit] <;> grind

def K0 (f : Three) : Three := fun a b c => mix b (f a b c) (f a (!b) (!c))

def controlled (a b : Bool) : Bool := if a then !b else b
def first (f : Three) : Three := fun a b c => f a (controlled a b) c
def last (f : Three) : Three := fun a b c => f a b (controlled a c)
def swapBC (f : Three) : Three := fun a b c => f a c b
def phase (f : Three) : Three := fun a b c => signBit a (f a b c)
def twice (x : Gaussian) : Gaussian := (2*x.1, 2*x.2)

theorem work_squared (f : Three) :
    K0 (K0 f) = fun a b c => twice (f a b c) := by
  funext a b c
  cases b <;> simp [K0, mix, signBit, twice] <;> omega

theorem joint_service (f : Three) :
    last (swapBC (K0 (first f))) = phase (swapBC (K0 f)) := by
  funext a b c
  cases a <;> cases c <;> simp [last, first, swapBC, controlled, K0, mix, phase, signBit]

theorem transport_alone (f : Three) : last (swapBC (first f)) = swapBC f := by
  funext a b c
  cases a <;> simp [last, first, swapBC, controlled]

#print axioms norm_pair
#print axioms work_squared
#print axioms joint_service
#print axioms transport_alone
end Crossing

namespace Crossing

/- The four-visitor discrepancy in Wave §09A. Each uij is √2 times the
ordered gate SWAP K on slots i, j. The three displayed Pauli operations
are the successive observables pulled back through this product. -/
abbrev Four := Bool → Bool → Bool → Bool → Gaussian

def u13 (f : Four) : Four := fun a b c d => mix c (f c b a d) (f (!c) b (!a) d)
def u23 (f : Four) : Four := fun a b c d => mix c (f a c b d) (f a (!c) (!b) d)
def u14 (f : Four) : Four := fun a b c d => mix d (f d b c a) (f (!d) b c (!a))
def u24 (f : Four) : Four := fun a b c d => mix d (f a d c b) (f a (!d) c (!b))
def minusI (x : Gaussian) : Gaussian := (x.2, -x.1)
def z3 (f : Four) : Four := fun a b c d => signBit c (f a b c d)
def y2x3 (f : Four) : Four := fun a b c d => signBit b (minusI (f a (!b) (!c) d))
def negx1y2 (f : Four) : Four := fun a b c d => signBit (!b) (minusI (f (!a) (!b) c d))
def discrepancy (f : Four) := u24 (u14 (u23 (u13 f)))

theorem through23 (f : Four) : z3 (u23 f) = u23 (y2x3 f) := by
  funext a b c d
  cases c <;> simp [z3, u23, y2x3, mix, signBit, minusI] <;> omega

theorem through13 (f : Four) : y2x3 (u13 f) = u13 (negx1y2 f) := by
  funext a b c d
  cases b <;> cases c <;> simp [u13, y2x3, negx1y2, mix, signBit, minusI] <;> omega

theorem through24 (f : Four) : z3 (u24 f) = u24 (z3 f) := by
  funext a b c d
  cases c <;> cases d <;> simp [z3, u24, mix, signBit] <;> omega

theorem through14 (f : Four) : z3 (u14 f) = u14 (z3 f) := by
  funext a b c d
  cases c <;> cases d <;> simp [z3, u14, mix, signBit] <;> omega

theorem observable (f : Four) : z3 (discrepancy f) = discrepancy (negx1y2 f) := by
  unfold discrepancy
  rw [through24, through14, through23, through13]

def zeroKet : Four := fun a b c d => if a || b || c || d then (0, 0) else (1, 0)

theorem observable_changes : z3 (discrepancy zeroKet) ≠ discrepancy (z3 zeroKet) := by
  intro h
  have h' := congrFun (congrFun (congrFun (congrFun h false) true) true) false
  revert h'
  decide

#print axioms through23
#print axioms through13
#print axioms through24
#print axioms through14
#print axioms observable
#print axioms observable_changes
end Crossing
