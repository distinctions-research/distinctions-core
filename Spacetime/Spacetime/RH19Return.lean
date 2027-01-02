module

public import Std

@[expose] public section

namespace ReturnHome19.Return
open Lean.Grind
set_option maxHeartbeats 1000000
section Ring
variable {K : Type} [CommRing K]
theorem binding (u v c : K) :
    (2*u-4*v*c)-2*(u+2*v*c) = -8*v*c := by grind
theorem localWeight (A t Z : K) (h : 2*(A-t)*Z=A-2*t) :
    2*(A-t)*(1-Z)=A := by grind
theorem bright (A t L : K) (h : (A-t)*L=t) :
    (A-t)*(1-L)=A-2*t := by grind
theorem energy (A t E : K) (h : E^2*(A-t)=A^2) :
    E^2*(A-t)^2=A^2*(A-t) := by grind
theorem signedKernel (c r : K) (h : c*(1+r)=r-1) :
    (1-3*c)*(1+r)=2*(2-r) ∧ (1+c)*(1+r)=2*r ∧
      (1-c)*(1+r)=2 ∧ (-2*c)*(1+r)=2*(1-r) := by grind
theorem vanish (r s : K) (h : r+s=1) :
    (1-r^2)^2=s^2*(1+r)^2 := by grind
theorem logical (a b : K) : (-a)*(-b) = a*b := by grind
theorem phase (a b : K) (h : a*b=1) :
    a^2*(b^2-1)=1-a^2 := by grind
theorem hotTerm (a b x y : K) :
    (a+b*x)*(a+b*y)-(a-b*x)*(a-b*y)=2*a*b*(x+y) := by grind
theorem distance (f h : K) :
    (2*h+4*h^2)*(1-f) = 2*((h+2*h^2)*(1-f)) := by grind
end Ring
section Order
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing
theorem speedTest (u v c : K) (p : 0 < v) (n : c < 0) :
    2*(u+2*v*c)<2*u-4*v*c := by
  have := mul_pos p (show 0 < -c by grind)
  grind
theorem returnSurvives (A t Z : K) (p : 0 ≤ t) (h : 2*t<A)
    (e : 2*(A-t)*Z=A-2*t) : 0 < Z ∧ 2*Z ≤ 1 := by
  have h1 : 0 < A-t := by grind
  constructor
  · apply Classical.byContradiction
    intro hz
    have := mul_nonneg (show 0 ≤ A-t by grind) (show 0 ≤ -Z by grind)
    grind
  · apply Classical.byContradiction
    intro hz
    have := mul_pos h1 (show 0 < 2*Z-1 by grind)
    grind
theorem highRate (f h e : K) (hp : 0 ≤ h) (hf : 1-f ≤ 2*e) :
    (h+2*h^2)*(1-f) ≤ (2*h+4*h^2)*e := by
  have := mul_nonneg hp hp
  have := mul_nonneg (show 0 ≤ h+2*h^2 by grind) (show 0 ≤ 2*e-(1-f) by grind)
  grind
end Order
#print axioms binding
#print axioms localWeight
#print axioms bright
#print axioms energy
#print axioms signedKernel
#print axioms vanish
#print axioms logical
#print axioms phase
#print axioms hotTerm
#print axioms distance
#print axioms speedTest
#print axioms returnSurvives
#print axioms highRate
end ReturnHome19.Return
