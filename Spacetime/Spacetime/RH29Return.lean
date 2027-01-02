module

public import Std

@[expose] public section

/- A true status means a miss. Right-hand flag names the next pair.
   The local sign is an input only when the current pair hits. -/
namespace ReturnHome29
open Lean.Grind
set_option maxHeartbeats 1800000
local infixl:55 " ⊻ " => Bool.xor

def flip (miss sign : Bool) : Bool := miss || sign
def move (x y p : Bool) : Bool × Bool :=
  let t := flip (x ⊻ y) p
  (x ⊻ t,y ⊻ t)

theorem unchangedGap : ∀ x y p : Bool,
  ((move x y p).1 ⊻ (move x y p).2) = (x ⊻ y) := by decide
theorem involution : ∀ x y p : Bool,
  move (move x y p).1 (move x y p).2 p = (x,y) := by decide
theorem missExchange : ∀ x y p : Bool,
  x ≠ y → move x y p = (y,x) := by decide
theorem hitUpdate : ∀ x p : Bool,
  move x x p = (x ⊻ p,x ⊻ p) := by decide
theorem adjacent : ∀ x y z p : Bool,
  ((move x y p).2 ⊻ z) = ((y ⊻ z) ⊻ flip (x ⊻ y) p) := by decide
theorem hiddenSwitch : ∀ x z p : Bool,
  ((move x x p).2 ⊻ z) = ((move x x (!p)).2 ⊻ (!z)) := by decide
theorem fixedMark : ∀ x z p : Bool,
  ((move x x p).2 ⊻ z) ≠ ((move x x (!p)).2 ⊻ z) := by decide

def status (before now answer : Bool) := before ⊻ flip now answer
theorem echo : ∀ before answer : Bool,
  (before ⊻ status before false answer) = answer := by decide
theorem hitMissMiss : ∀ p : Bool, status false true p = true := by decide
theorem mustHit : ∀ p : Bool, status true true p = false := by decide
theorem returnBound : ∀ p q : Bool,
  status true (status false true p) q = false := by decide
theorem forceRule (f : Bool → Bool → Bool)
    (h : f false true ≠ f false false)
    (m : ∀ p, (true ⊻ f true p) = false)
    (g p : Bool) :
    f g p = (g || (p ⊻ f false false)) := by
  cases g
  · cases p
    · cases f false false <;> rfl
    · cases e : f false false <;> cases d : f false true <;> grind
  · specialize m p
    cases d : f true p <;> grind
section
variable {F : Type} [CommRing F]
theorem complement (a b c : F) (h : a^2+b^2+c^2=1) (z : c=0) :
    a^2+b^2=1 := by grind
theorem selfReturn (x y z : F) (h : x^2+y^2+z^2=1)
    (a : x=0) (b : y=0) : z^2=1 := by grind
theorem cubicTurn (a b c : F) (h : a=b*c) (g : b=0) : a=0 := by grind
theorem normCertificate (p t : F) (eq : p^2=p) (fix : t*p=p) :
    (t-p)^2=t^2-p := by grind
theorem scaledPower (d w : F) (h : d^4=w*d^2) :
    (d^2-w)*d^2=0 := by grind
end
#print axioms unchangedGap
#print axioms involution
#print axioms missExchange
#print axioms hitUpdate
#print axioms adjacent
#print axioms hiddenSwitch
#print axioms fixedMark
#print axioms echo
#print axioms hitMissMiss
#print axioms mustHit
#print axioms returnBound
#print axioms forceRule
#print axioms complement
#print axioms selfReturn
#print axioms cubicTurn
#print axioms normCertificate
#print axioms scaledPower
end ReturnHome29
