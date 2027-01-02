module

public import Std

@[expose] public section

/- Elementary identities used in One way to bind. All scalars here are
   formal ring elements. No spectral or spacetime theorem is assumed. -/
namespace ReturnHome28
open Lean.Grind
set_option maxHeartbeats 1500000
local infixl:55 " ⊻ " => Bool.xor

def act (x l r y : Bool) : Bool := (l == r) && (x ⊻ y)

def next (x l r y : Bool) : Bool × Bool :=
  let c := act x l r y
  (l ⊻ c, r ⊻ c)

theorem facingInvariant : ∀ x l r y : Bool,
    ((next x l r y).1 ⊻ (next x l r y).2) = (l ⊻ r) := by decide

theorem blocked : ∀ x l r y : Bool, l ≠ r → next x l r y = (l,r) := by decide

theorem reversible : ∀ x l r y : Bool,
    next x (next x l r y).1 (next x l r y).2 y = (l,r) := by decide

theorem sameTurn : ∀ x l r y : Bool,
    act x (next x l r y).1 (next x l r y).2 y = act x l r y := by decide

theorem exchange : ∀ x s y : Bool,
    ((x ⊻ (next x s s y).1),((next x s s y).2 ⊻ y)) =
    ((s ⊻ y),(x ⊻ s)) := by decide

theorem leftChanges : ∀ x s y : Bool,
    act (!x) s s y = !(act x s s y) := by decide

theorem rightChanges : ∀ x s y : Bool,
    act x s s (!y) = !(act x s s y) := by decide

theorem fourBodies : ∀ x s g t y : Bool,
    let u := next x s s g
    let v := next g t t y
    act u.2 g g v.1 = (u.1 ⊻ v.2) := by decide

theorem signProduct : ∀ s t u : Bool,
    ((u && s) ⊻ (u && t)) = (u && (s ⊻ t)) := by decide

section
variable {F : Type} [CommRing F]

theorem secondAndFourth (l r : F) :
    2*(l^2+r^2)^2-((l^2+r^2)^2+4*l^2*r^2)=(l^2-r^2)^2 := by grind

theorem lapExcess (x : F) :
    8*(36-8*x)-(4-x)*(36+7*x)=7*(x-4)^2+32 := by grind

theorem relativeBound (x : F) :
    43*(8*x)-4*(36+14*x)=144*(2*x-1) := by grind

theorem quadraticContrast (k j h : F) :
    (1-j*h^2)^2-(1-j*h^2)*(1-k*h^2) =
      (1-j*h^2)*(k-j)*h^2 := by grind

theorem tangentIdentity (k x y : F) :
    (1+k*x*y)^2-k*(x+y)^2 = (1-k*x^2)*(1-k*y^2) := by grind

theorem sumCorrection (x : F) :
    x*(4-x)*16 = (2*x+1)*(36-8*x)-36 := by grind

theorem transverseTest (a b t v : F)
    (ha : a = 1) (h : (1+t*v)*b+t*a=0) :
    t*(1+b*v) = -b := by grind
end

#print axioms facingInvariant
#print axioms blocked
#print axioms reversible
#print axioms sameTurn
#print axioms exchange
#print axioms leftChanges
#print axioms rightChanges
#print axioms fourBodies
#print axioms signProduct
#print axioms secondAndFourth
#print axioms lapExcess
#print axioms relativeBound
#print axioms quadraticContrast
#print axioms tangentIdentity
#print axioms sumCorrection
#print axioms transverseTest
end ReturnHome28
