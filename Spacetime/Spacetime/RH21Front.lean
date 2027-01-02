module

public import Std

@[expose] public section

/-! ReturnHome XXI · selected finite steps in front/Front.md.
The operators, spectral limits and inference from data are written arguments. -/

namespace ReturnHome21.Front
open Lean.Grind
set_option maxHeartbeats 1000000

section Algebra
variable {K : Type} [CommRing K]

theorem degreeTwoFourth (e d p : K) :
    e^2+p*(d-p)+(e-p)*p=e^2+(d+e)*p-2*p^2 := by grind

theorem quadraticSum (d e a b : K)
    (hm : (d+e)*a-2*a^2=(d+e)*b-2*b^2) (hne : a ≠ b)
    (nz : ∀ x y : K, x*y=0 → x=0 ∨ y=0) :
    d+e=2*(a+b) := by
  have h := nz (a-b) (d+e-2*(a+b)) (by grind)
  grind

theorem shiftedScalar (x g u : K)
    (h : x+g*u=x-g*u)
    (cancel : ∀ y : K, 2*g*y=0 → y=0) :
    u=0 := by
  apply cancel
  grind

theorem shiftedSquare (q r cross : K)
    (h : q+r+2*cross=q+r-2*cross)
    (cancel : ∀ y : K, 4*y=0 → y=0) :
    cross=0 := by
  apply cancel
  grind

theorem pairedNumerator (u v X Y r : K) :
    (u*X-v*Y)*(r+u*Y+v*X)+(u*Y-v*X)*(r+u*X+v*Y)=
      (u-v)*(r*(X+Y)+2*(u+v)*X*Y) := by grind

/-- The group velocity bound as a polynomial certificate, with denominators cleared. -/
theorem frontIdentity (y b h : K) :
    b^2*(4*h*(3*y-b)^2-b^2*(4*h-y*(y-b)^2))=
       y*((b^2*(y-b)+18*h)^2+12*h*(b^3-27*h)) := by grind

theorem amgmGap (x y : K) :
    (x+2*y)^3-27*x*y^2=(x-y)^2*(x+8*y) := by grind

theorem threeDirections (x y z : K) :
    3*(x^2+y^2+z^2)-(x+y+z)^2=(x-y)^2+(x-z)^2+(y-z)^2 := by grind

end Algebra

section Order
open OrderedRing
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem secondRootImpossible (a b d e : K)
    (hm : d+e=2*(a+b)) (hd : b+3*a ≤ d)
    (hp : 0 ≤ a) (he : b < e) : False := by grind

theorem pairedOrder (u v x y : K)
    (hu : v ≤ u) (hx : y ≤ x) (hv : 0 ≤ v) (hy : 0 ≤ y) :
    0 ≤ u*x-v*y := by
  have : 0 ≤ x := by grind
  have h1 := mul_nonneg (show 0 ≤ u-v by grind) this
  have h2 := mul_nonneg hv (show 0 ≤ x-y by grind)
  grind

end Order
#print axioms degreeTwoFourth
#print axioms quadraticSum
#print axioms shiftedScalar
#print axioms shiftedSquare
#print axioms pairedNumerator
#print axioms frontIdentity
#print axioms amgmGap
#print axioms threeDirections
#print axioms secondRootImpossible
#print axioms pairedOrder
end ReturnHome21.Front
