module

public import Std

@[expose] public section

/- Local finite and algebraic checks for ReturnHome XXX. -/
namespace ReturnHome30
open Lean.Grind
set_option maxHeartbeats 1800000
local infixl:55 " ⊻ " => Bool.xor
def act (x y a : Bool) :=
  let d := (x ⊻ y) || a
  (x ⊻ d, y ⊻ d)
theorem reversible : ∀ x y a : Bool,
  act (act x y a).1 (act x y a).2 a = (x,y) := by decide
theorem preserved : ∀ x y a : Bool,
  ((act x y a).1 ⊻ (act x y a).2) = (x ⊻ y) := by decide
theorem adjacent : ∀ x y z a : Bool,
  ((act x y a).2 ⊻ z) = ((y ⊻ z) ⊻ ((x ⊻ y) || a)) := by decide
theorem reunite : ∀ a b c d e f : Bool,
  (a ⊻ b)=(d ⊻ e) → (b ⊻ c)=(e ⊻ f) →
  (a ⊻ b ⊻ c)=(d ⊻ e ⊻ f) → (a,b,c)=(d,e,f) := by decide
-- For each side, toggle parity equals number of job swaps plus misses modulo 2.
theorem evenJobs : ∀ a b c d e f g h : Bool,
  (a ⊻ e)=(c ⊻ g) → (b ⊻ f)=(d ⊻ h) →
  (e ⊻ f)=(g ⊻ h) → (a ⊻ b)=(c ⊻ d) := by decide
def rot {T : Type} (a : T × T × T) := (a.2.1,a.2.2,a.1)
theorem cycle {T : Type} (a : T × T × T) : rot (rot (rot a)) = a := by rfl
def cc (a : Bool × Bool × Bool) := (!a.1,!a.2.1,!a.2.2)
def pair (j : Bool) (a : Bool × Bool × Bool) :=
  if j then (a.1,a.2.2,a.2.1) else (a.2.1,a.1,a.2.2)
theorem sameRepresentation : ∀ j a, pair j (cc a) = cc (pair j a) := by
  intro j a
  cases j <;> rfl
section
variable {R : Type} [CommRing R]
-- Crossing lag multiplied by gamma times the two positive velocity gaps.
def offset (a b x y z : R) := a*(y-z) + b*(y-x)
theorem translate (a b x y z s : R) :
   offset a b (x+s) (y+s) (z+s) = offset a b x y z := by
  unfold offset; grind
theorem timeShift (v w u x y z s : R) :
   offset (w-v) (u-w) (x+v*s) (y+w*s) (z+u*s) =
   offset (w-v) (u-w) x y z := by unfold offset; grind
theorem energyTangent (v w u : R) :
    (u-w)*v - (u-v)*w + (w-v)*u = 0 := by grind
theorem momentumTangent (v w u : R) :
    (u-w) - (u-v) + (w-v) = 0 := by grind
theorem oddContribution (r i s j : R) :
  (r*s+i*j)-(r*s-i*j) = 2*i*j := by grind
theorem phaseReturn (a b c : R) (h : a+b+c=1) (t x y z : R) :
  a*x+b*y+c*z-t=a*(x-t)+b*(y-t)+c*(z-t) := by grind
end
#print axioms reversible
#print axioms preserved
#print axioms adjacent
#print axioms reunite
#print axioms evenJobs
#print axioms cycle
#print axioms sameRepresentation
#print axioms translate
#print axioms timeShift
#print axioms energyTangent
#print axioms momentumTangent
#print axioms oddContribution
#print axioms phaseReturn
end ReturnHome30
