module

public import Std

@[expose] public section

/- ReturnHome XXXI. Algebraic fragments only. No GR, real analysis or scattering claims here. -/
namespace ReturnHome31
open Lean.Grind
variable {T : Type}
abbrev Four (T : Type) := T × T × T × T
def s₁ (q : Four T) : Four T := (q.2.1,q.1,q.2.2.1,q.2.2.2)
def s₂ (q : Four T) : Four T := (q.1,q.2.2.1,q.2.1,q.2.2.2)
def s₃ (q : Four T) : Four T := (q.1,q.2.1,q.2.2.2,q.2.2.1)
def tailFlight (q : Four T) := s₁ (s₂ (s₃ q))
def A (q : Four T) := tailFlight (s₂ (s₁ (s₂ q)))
def B (q : Four T) := tailFlight (s₁ (s₂ (s₁ q)))
theorem rankBraid (q : Four T) : s₂ (s₁ (s₂ q)) = s₁ (s₂ (s₁ q)) := by rfl
theorem reversalA (a b c d : T) : A (a,b,c,d) = (d,c,b,a) := by rfl
theorem reversalB (a b c d : T) : B (a,b,c,d) = (d,c,b,a) := by rfl
theorem inverse (q : Four T) : B (A q) = q := by rfl
theorem frozen : 2*5117*25 < 2*4000*35 := by decide
section
variable {R : Type} [CommRing R]
theorem ballastE (x y : R) : -3*x+9*y-9*y+3*x=0 := by grind
theorem ballastP (x y : R) (h : x = 3*y) :
  -3*(-x)+9*(-y)-9*y+3*x=0 := by grind
theorem spectral (a b c : R) (x y z : R) :
  y*(a*z+x*c) - b*x*z = a*y*z+x*y*c-x*b*z := by grind
theorem constantAngle (a x : R) : a*x*x+x*x*a-x*a*x=a*x^2 := by grind
theorem additive (u v w : R) :
   (u-v)+(v-w)-(u-w) = 0 := by grind
theorem torqueCoefficient : (2: Int)*12*6-85=59 := by decide
theorem torque (u h k r e : R) (m : r*r=2)
  (a : e = r*h+u) (b : h = -(6*k)) : r*u = r*e+12*k := by grind
theorem variance (a b c x : R) :
   c*(a-2*x*b+x*x*c) = a*c-b*b+(c*x-b)^2 := by grind
theorem mismatch (q r u v : R) :
  (q-u)^2+(r+v)^2 - ((q-u)^2+(r-v)^2) = 4*r*v := by grind
theorem determinant (a b c d : R) :
  (a*b+c*d)^2 + (a*d-b*c)^2 = (a*a+c*c)*(b*b+d*d) := by grind
end
#print axioms rankBraid
#print axioms reversalA
#print axioms reversalB
#print axioms inverse
#print axioms frozen
#print axioms ballastE
#print axioms ballastP
#print axioms spectral
#print axioms constantAngle
#print axioms additive
#print axioms torqueCoefficient
#print axioms torque
#print axioms variance
#print axioms mismatch
#print axioms determinant
end ReturnHome31
