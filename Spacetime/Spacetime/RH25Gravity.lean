module

public import Std

@[expose] public section

/- Checked algebra only. Spatial PDE, control of jets, positivity, and asymptotics
   are arguments in the accompanying manuscript. -/
namespace ReturnHome25.Gravity
open Lean.Grind
set_option maxHeartbeats 2800000
variable {K : Type} [CommRing K]

theorem inverse (H dH S C D dD ddD dS dC : K)
    (p : dD = -6*H*S-4*C) (q : ddD = -6*dH*S-6*H*dS-4*dC)
    (r : dS = -6*H*S-2*C) (w : dC = D-3*H*C) :
    6*dH*S = -ddD-6*H*dD-4*D := by grind

theorem recurrence (a b x y : K) :
    a^2*x+b^2*y = (a+b)*(a*x+b*y)-a*b*(x+y) := by grind

theorem jointWitness (a b u v y w H dw : K)
    (p : y = u+v) (q : dw = -6*H*w-a*v-b*u) :
    (a-b)*u = dw+6*H*w+a*y := by grind

theorem firstRead (L s H x z : K)
    (p : z = -3*L) (q : x = -12*H*L-6*s*L-3*H*z) :
    x = (-3*H-6*s)*L := by grind

theorem staticOccupation (s u : K) (p : u^2=(1-s)*(s+7)) :
    (10+2*s)^2+4*u^2=2*(64+8*s) ∧
    (2+2*s)^2+4*u^2=2*(16-8*s) := by grind

theorem unfreeze (s h : K) :
    12*h*(4*(64+8*s)+(16-8*s))-12*h*272=288*h*s := by grind

theorem virial (dH dZ k P r H Z : K)
    (p : 2*dH = -k*(r+P)) (q : dZ = 2*P-3*H*Z) :
    4*dH+k*dZ = -2*k*r-3*k*H*Z := by grind

theorem commonDilution (a b u v t : K) :
    a*(v+t*b)-b*(u+t*a)=a*v-b*u := by grind

theorem traceShift (x t q : K) :
    2*(q+2*t*x+3*t^2)-(x+3*t)^2 =
    2*q-x^2-2*t*x-3*t^2 := by grind

theorem clockDifference (A B C j k : K)
    (h : C+2*A*j=0) (g : C+2*B*k=0) :
    2*(A*j-B*k)=0 := by grind

theorem evenBlock (x : K) :
    (11-2*x)*(29-2*x)-63 = 4*(x-4)*(x-16) := by grind
theorem oddBlock (x : K) :
    (11-2*x)*(9-2*x)-63 = 4*(x-1)*(x-9) := by grind

theorem seventh (x y : K) (t : x^2+y^2=1) :
    7*(x-1)^3*(x+1)^3*y = -7*y^7 := by grind

theorem harmonic (s : K) :
    35*s-21*(3*s-4*s^3)+7*(5*s-20*s^3+16*s^5)-
      (7*s-56*s^3+112*s^5-64*s^7) = 64*s^7 := by grind

#print axioms inverse
#print axioms recurrence
#print axioms jointWitness
#print axioms firstRead
#print axioms staticOccupation
#print axioms unfreeze
#print axioms virial
#print axioms commonDilution
#print axioms traceShift
#print axioms clockDifference
#print axioms evenBlock
#print axioms oddBlock
#print axioms seventh
#print axioms harmonic
end ReturnHome25.Gravity
