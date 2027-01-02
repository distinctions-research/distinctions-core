module

public import Std

@[expose] public section

namespace ReturnHome22.Vacancy
open Lean.Grind
set_option maxHeartbeats 800000
variable {R : Type} [CommRing R]

theorem exchangeOnShell (a b c : R) (h : a + b + c = 0) :
    a*b*c^2 + b*c*a^2 + c*a*b^2 = 0 := by grind

theorem sixTerms (a b c : R) (h : a+b+c=0) :
    (b-a)^2*c^2 + (c-b)^2*a^2 + (a-c)^2*b^2 =
    2*(b^2*c^2+c^2*a^2+a^2*b^2) := by grind

theorem portWeight (w r x y : R) (h : w*r=1) (e : x*r=y) : x=y*w := by grind

theorem difference (a b u v : R) (h : a*u=1) (k : b*v=1) :
    (u-v)*a*b=b-a := by grind

theorem axes (a b x y z : R) :
    (x-y)*((4*b*x+4*a*y+z)-(4*a*x+4*b*y+z)) =
    -4*(a-b)*(x-y)^2 := by grind

theorem scaledPort (g h c u : R) (f : g*c=u) (k : h*c=u)
    (cancel : ∀ x y : R, x*c=y*c → x=y) : g=h :=
  cancel g h (f.trans k.symm)

theorem bellCertified : (385 : Nat)^2 > 2*270^2 := by decide

#print axioms exchangeOnShell
#print axioms sixTerms
#print axioms portWeight
#print axioms difference
#print axioms axes
#print axioms scaledPort
#print axioms bellCertified
end ReturnHome22.Vacancy
