module

public import Std

@[expose] public section

/-! Static cancellation, motion, and the different duty of maintaining
perfect visibility for waves at two frequencies. -/
namespace ReturnHome17.Speed
open Lean.Grind
set_option maxHeartbeats 1000000

section Algebra
variable {K : Type} [CommRing K]

theorem static (a b z : K) :
    a*z-2*b*z=(a-2*b)*z := by grind

theorem half (a b z : K) (h : a=2*b) : a*z-2*b*z=0 := by grind

theorem doubled (a z : K) : a*z+a*z-2*a*z=0 := by grind

theorem lift (u v p q t : K) :
    (u*p+v*q)*t-(t*u*p+t*v*q)=0 := by grind

theorem gram (a b r s : K) :
    (a^2+b^2)*(r^2+s^2)-(a*r+b*s)^2=(a*s-b*r)^2 := by grind

theorem crossed (a b x y d : K)
    (hx : (a-b)*x=d) (hy : (a-b)*y=d) : (a-b)*(x-y)=0 := by grind

end Algebra

section Distinguish
variable {K : Type} [Field K]

theorem necessary (a b z : K) (nz : z ≠ 0) (h : a*z-2*b*z=0) :
    a=2*b := by rw [static] at h; grind

theorem twice (a b z : K) (nz : z ≠ 0) (h : a*z+a*z-2*b*z=0)
    (char : (2:K) ≠ 0) :
    a=b := by
  have : 2*(a-b)*z=0 := by grind
  grind

theorem speeds (a b x y d : K) (ne : x ≠ y)
    (hx : (a-b)*x=d) (hy : (a-b)*y=d) : a=b ∧ d=0 := by
  have := crossed a b x y d hx hy
  grind

theorem perfect (a b x y d r : K) (ne : x ≠ y)
    (hx : r^2+((a-b)*x-d)^2=r^2) (hy : r^2+((a-b)*y-d)^2=r^2) :
    a=b ∧ d=0 := by
  have p : ((a-b)*x-d)^2=0 := by grind
  have q : ((a-b)*y-d)^2=0 := by grind
  exact speeds a b x y d ne (by grind) (by grind)

theorem conflict (a b x y d r z : K) (ne : x ≠ y) (nz : z ≠ 0) (na : a ≠ 0)
    (hx : r^2+((a-b)*x-d)^2=r^2) (hy : r^2+((a-b)*y-d)^2=r^2)
    (h : a*z-2*b*z=0) : False := by
  have f := necessary _ _ _ nz h
  have g := (perfect _ _ _ _ _ _ ne hx hy).1
  grind
end Distinguish

section Positive
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing

theorem saturated (p q u v : K) (hp : 0 < p) (hq : 0 < q)
    (hu : u ≤ 1) (hv : v ≤ 1) (avg : p*u+q*v=p+q) : u=1 ∧ v=1 := by
  have a := mul_nonneg (show 0 ≤ p by grind) (show 0 ≤ 1-u by grind)
  have b := mul_nonneg (show 0 ≤ q by grind) (show 0 ≤ 1-v by grind)
  constructor
  · by_cases e : u=1
    · exact e
    have := mul_pos hp (show 0 < 1-u by grind)
    grind
  · by_cases e : v=1
    · exact e
    have := mul_pos hq (show 0 < 1-v by grind)
    grind

theorem split_windows (a b d : K) :
    b-a ≤ 2*(d-a) ∨ b-a ≤ 2*(b-d) := by grind
end Positive
#print axioms static
#print axioms half
#print axioms doubled
#print axioms lift
#print axioms gram
#print axioms crossed
#print axioms necessary
#print axioms twice
#print axioms speeds
#print axioms perfect
#print axioms conflict
#print axioms saturated
#print axioms split_windows
end ReturnHome17.Speed
