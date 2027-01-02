module

public import Std

@[expose] public section

/-! Local algebra only. No differential or spectral claims are encoded. -/
namespace Motion
variable {A : Type} [Lean.Grind.CommRing A]
theorem cost (p q : A) : p*(p-q)+q*(q-p)=(p-q)^2 := by grind

def orderDifference (a x y : A) := (a*x)*(a*y) - (-(a*y)*(a*x))
theorem square (a x y z : A) :
    (orderDifference a x y)^2 + (orderDifference a x z)^2 =
    4*a^4*x^2*(y^2+z^2) := by
  unfold orderDifference
  grind

theorem localTrace (v x y z k : A) :
    (-k + 2*x^2*(y^2+z^2)) +
    (k + (x-v)*(-x*(y^2+z^2)) + y*(-x^2*y)+z*(-x^2*z))
    = v*x*(y^2+z^2) := by grind

theorem traceWithBareMass (v x n k m : A) :
    (-k+2*(x^2+m^2)*n) + (k-(x-v)*x*n-(x^2+m^2)*n) =
    v*x*n + m^2*n := by grind

theorem energy (x y dx dy : A) :
    dx^2+dy^2+x^2+y^2-2*(y*dx-x*dy)=(dx-y)^2+(dy+x)^2 := by grind

theorem interaction (e h n : A) :
    ((1-e^2*h)^2-1)*n=e^2*(-2*h*n+e^2*h^2*n) := by grind

theorem phaseKick (x y a b p : A) :
    (a-p*y)^2+(b+p*x)^2-(a^2+b^2)=2*p*(x*b-y*a)+p^2*(x^2+y^2) := by grind

theorem orientedCharge (x y a b : A) :
    (-y)*a-x*(-b) = -(y*a-x*b) := by grind

theorem sameSource (x y : A) : x^2+(-y)^2=x^2+y^2 := by grind

theorem fieldRecoil (x g n m : A) : -x*n*g + -x*m*g + x*(n+m)*g=0 := by grind

theorem passive (l s a b c : A) :
    (-s)*(a-l*b) - c + (s*a+c) = l*s*b := by grind

theorem beam (k x a : A) (h : (1+k^2)*x^2=a^2) :
    a^2+k^2*x^2+x^2=2*a^2 := by grind

theorem beamSplit (k x a : A) (h : (1+k^2)*x^2=a^2) :
    a^4 - (k*x*a)^2 = x^2*a^2 := by grind

theorem directContrast (r : A) :
    240*r^2-10384*r^3-8672*r^4-1536*r^5 =
    16*r^2*(15-649*r-542*r^2-96*r^3) := by grind

theorem mixedContrast (r : A) :
    2112*r^2-15216*r^3-14208*r^4-2688*r^5 =
    48*r^2*(44-317*r-296*r^2-56*r^3) := by grind

def mixedSign (a b : Int) := 44*b^3-317*a*b^2-296*a^2*b-56*a^3
theorem mixedBrackets : mixedSign 124 1000 > 0 ∧ mixedSign 125 1000 < 0 := by decide

def directSign (a b : Int) := 15*b^3-649*a*b^2-542*a^2*b-96*a^3
theorem directBrackets : directSign 22 1000 > 0 ∧ directSign 23 1000 < 0 := by decide

theorem railBalance (j p a b : A) :
    (2*j*a)^2 + (2*j*b)^2 + 4*j^2*(p*(1-p)-(a^2+b^2)) =
    4*j^2*p*(1-p) := by grind

theorem railFourth (j aa ab bb : A) :
    3*j^2*(aa+2*ab+bb) - 4*j^2*(aa+ab+bb+j^2) =
    -4*j^4-j^2*(aa-2*ab+bb) := by grind

#print axioms railBalance
#print axioms railFourth
#print axioms cost
#print axioms square
#print axioms localTrace
#print axioms traceWithBareMass
#print axioms energy
#print axioms interaction
#print axioms phaseKick
#print axioms orientedCharge
#print axioms sameSource
#print axioms fieldRecoil
#print axioms passive
#print axioms beam
#print axioms beamSplit
#print axioms directContrast
#print axioms mixedContrast
#print axioms mixedBrackets
#print axioms directBrackets
end Motion
