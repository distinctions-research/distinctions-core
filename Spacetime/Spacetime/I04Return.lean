module

public import Std

@[expose] public section

/- I04. Local identities only. No assumptions about collision or continuum operators. -/
namespace ReturnClock
variable {R : Type} [Lean.Grind.CommRing R]

theorem tilt (v k l m e h : R) :
    v*(k^2*m^2+e^2+k^2*(l^2-m^2)*h^2-2*k*e*l*h) +
    (1-v*k*h)*(k*h*(l^2-m^2)-e*l) =
    v*(k^2*m^2+e^2)-e*l+k*h*(l^2-m^2-v*e*l) := by grind

theorem coneLoad (v k l m e : R) :
    (v*(k^2*m^2+e^2)-e*l)-v*k^2*(m^2-l*(l-v*e)) =
    (v*k^2*l-e)*(l-v*e) := by grind

theorem coneLength (v k l m e : R)
    (h : l^2-m^2-v*e*l=0) (u : e=v*k^2*l) :
    l^2*(1-v^2*k^2)=m^2 := by grind

theorem ratio (v k l m e h : R) (f : e=v*k^2*l) (g : m^2=l^2*(1-v^2*k^2)) :
    k^2*m^2+e^2+k^2*(l^2-m^2)*h^2-2*k*e*l*h =
    k^2*l^2*(1-v*k*h)^2 := by grind

theorem echoTrace (a b v : R) :
    a^2+b^2-2*v^2*a*b=(1-v^2)*(a^2+b^2)+v^2*(a-b)^2 := by grind

theorem echoDet (a b v : R) :
    (a^2-v^2*a*b)*(b^2-v^2*a*b) - (v*b*(a-b))*(v*a*(b-a))
    = (1-v^2)^2*a^2*b^2 := by grind

theorem characteristic (a b x t : R) :
    x^2-(a^2+b^2+t*(a-b)^2)*x+a^2*b^2 =
    (x-a^2)*(x-b^2)-t*(a-b)^2*x := by grind

theorem latticeTilt (v g : R) (h : g^2*(1-v^2)=1) :
    (g^2-(-v*g)^2=1) ∧ ((-g*v)^2-g^2 = -1) ∧ (g*(-g*v)-(-v*g)*g=0) := by grind

theorem bond (x y : R) : (x-y)^2+(x+y)^2 = 2*(x^2+y^2) := by grind

theorem phaseSlip (e : R) : (e-1)*(e+1)+1=e^2 := by grind

theorem leakage (c s : R) (h : c^2+s^2=1) :
    (1-c)^2+s^2=2*(1-c) := by grind


#print axioms tilt
#print axioms coneLoad
#print axioms coneLength
#print axioms ratio
#print axioms echoTrace
#print axioms echoDet
#print axioms characteristic
#print axioms latticeTilt
#print axioms bond
#print axioms phaseSlip
#print axioms leakage
end ReturnClock
