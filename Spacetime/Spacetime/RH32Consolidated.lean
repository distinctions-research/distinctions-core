module

public import Std

@[expose] public section

/- ReturnHome XXXII. Local algebra, independent of the analytic packet limits. -/
namespace ReturnHome32
open Lean.Grind
set_option maxHeartbeats 1000000
variable {R : Type} [CommRing R]

-- The antisymmetric sector at P = pi. Shifted K+B+6.
def contact (x y z w : R) :=
  (9*x-y,-x+11*y-2*w,9*z-w,-z+11*w-2*y)
theorem oddCloud (x y : R) :
    contact x y (-x) (-y) = (9*x-y,-x+13*y,-(9*x-y),-(-x+13*y)) := by
  unfold contact
  simp only [Prod.mk.injEq]
  grind
theorem characteristic (d : R) :
    (d-9)*(d-13)-1 = (d-11)^2-5 := by grind
theorem doublet (r : R) (h : r*r=5) :
    ((11+r)-9)*((11+r)-13)=1 ∧ ((11-r)-9)*((11-r)-13)=1 := by grind

-- Eliminate the two square roots from a four-coordinate determinant.
theorem sheets (a b c d s t : R) :
  (a*s*t+b*s+c*t+d)*(-a*s*t+b*s-c*t+d)*
  (-a*s*t-b*s+c*t+d)*(a*s*t-b*s-c*t+d) =
  ((b*b-t*t*a*a)*s*s+d*d-t*t*c*c)^2-4*s*s*(b*d-t*t*a*c)^2 := by grind

-- All powers share a single denominator.
theorem channels (x y r u v : R) :
  (x-r)^2+(y+u+v)^2 =
  ((x-r)^2+(-y+u+v)^2) + 4*y*u + 4*y*v := by grind
theorem peak (r : R) : (1+r)^2-4*r=(r-1)^2 := by grind
theorem matchBoth (x y a b c : R) (eq : c*(x-y)=a*y-b*x) :
   x*(c+b)=y*(c+a) := by grind
theorem flight (R0 v w c m n : R)
    (eq : R0*(v-w)=c*(n-m)) : R0*v+c*m=R0*w+c*n := by grind
theorem refocus (a b u v t : R)
    (h : a*(u-t)=b*(v-t)) :
    a*u-a*t=b*v-b*t := by grind
theorem price (x y r : R) :
   (x-y*r)^2+(y+x*r)^2=(x^2+y^2)*(1+r^2) := by grind
theorem exchange {T : Type} (s : T × T) : s.swap.swap=s := by rfl
#print axioms oddCloud
#print axioms characteristic
#print axioms doublet
#print axioms sheets
#print axioms channels
#print axioms peak
#print axioms matchBoth
#print axioms flight
#print axioms refocus
#print axioms price
#print axioms exchange
end ReturnHome32
