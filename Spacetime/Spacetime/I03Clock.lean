module

public import Std

@[expose] public section

/- Polynomial steps only. The distributional and dynamical arguments are in the note. -/
namespace Clock
variable {A : Type} [Lean.Grind.CommRing A]

-- z = frequency / spatial wave number. Spatial stress is fixed in the z-direction
-- by conservation. p = a+b, j=(u,v), traceless norm doubled = (a-b)^2 + 4c^2.
def exch (r u v a b c z : A) :=
  2*(r^2-2*(u^2+v^2+z^2*r^2)+(a^2+b^2+2*c^2+2*z^2*(u^2+v^2)+z^4*r^2)) -
    (r-a-b-z^2*r)^2
theorem split (r u v a b c z : A) :
    exch r u v a b c z =
    (a-b)^2+4*c^2+(1-z^2)*((1-z^2)*r^2+2*r*(a+b)-4*(u^2+v^2)) := by
  unfold exch
  grind
theorem shell (r u v a b c : A) : exch r u v a b c 1 = (a-b)^2+4*c^2 := by
  rw [split]; grind
theorem silent (r u v x : A) : exch r u v x x 0 1 = 0 := by
  rw [shell]; grind
theorem scalarProbe (r x y : A) :
    (r-(r+2*y*r)+2*x*r)^2=4*(x-y)^2*r^2 := by grind
theorem slope (x b c h : A) :
    b*x^2*(1-h^2) + c*(4*x*h)^2 = x^2*(b+(16*c-b)*h^2) := by grind
theorem meanSlope (x b c : A) :
    3*x^2*b+x^2*(16*c-b)=x^2*(2*b+16*c) := by grind
theorem radialDecomposition (x u v d : A) :
    (1-x)*d^2+x*(1+2*u*d+v*d^2) = x+2*x*u*d+(1-x+x*v)*d^2 := by grind
theorem staticSplit (r u v a b c : A) :
    exch r u v a b c 0 =
    (r+a+b)^2 + (a-b)^2 + 4*c^2 - ((a+b)^2+4*(u^2+v^2)) := by
  rw [split];grind
theorem stripe (d w : A) :
    (d+w)^2+2*(d+w)*w=d^2+4*d*w+3*w^2 := by grind
theorem gap (e : A) : (1+e)*(3+e)-(2-e)^2=8*e-1 := by grind
theorem compactSign : (1:Int)*3-2^2 = -1 := by decide
theorem traceTest (b r d : A) : (b+d*r)-3*b=d*r-2*b := by grind
theorem rankOne (a b c d : A) : (a*c+b*d)^2+(a*d-b*c)^2=(a^2+b^2)*(c^2+d^2) := by grind
#print axioms split
#print axioms shell
#print axioms silent
#print axioms scalarProbe
#print axioms slope
#print axioms meanSlope
#print axioms radialDecomposition
#print axioms staticSplit
#print axioms stripe
#print axioms gap
#print axioms compactSign
#print axioms traceTest
#print axioms rankOne
end Clock
