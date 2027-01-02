module

public import Std

@[expose] public section

/-! ReturnHome XIX. Scalars for two hot route qubits and the kinetic
    certificate. The reduction of the encounter graph to the five-frequency
    polynomial and its integer sign certificate are outside this file. -/
namespace ReturnHome19.Carrier
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1000000

section Algebra
variable {K : Type} [CommRing K]

theorem fourSigns (a b c : K) :
  (a+b+c)^2+(-a+b-c)^2+(a-b-c)^2+(-a-b+c)^2 =
    4*(a^2+b^2+c^2) := by grind

theorem fourGap (p m n a b : K) (x : 8*a=p*(4+m)) (y : 8*b=p*(4+n)) :
    8*(a-b)=p*(m-n) := by grind

theorem corner (r q : K) (root : r^2=2) :
    (1+r)*(q^2+4)-4*(q+2)=(1+r)*(q-2*(r-1))^2 := by grind

theorem coefficient (a b c : K) :
    4*a*(a+b+c) = (2*a+b)^2+(4*a*c-b^2) := by grind

theorem energy (x u v : K) :
  x*(x^2-4*x+4*(1-u))*(x^2-8*x+16*u)-
  v*((x^2-4*x+4*(1-u))*(x^2-8*x+16*u)
  +x*(2*x-4)*(x^2-8*x+16*u)+x*(x^2-4*x+4*(1-u))*(x-4)) =
  x*(x^2-4*x+4*(1-u))*(x^2-8*x+16*u)-
  4*v*(x^4-10*x^3+22*x^2-12*x+10*u*x^2-20*u*x+16*u-16*u^2) := by grind

theorem endpoint (x v : K) :
   x*(x^2-4*x+4)*(x^2-8*x)-v*(x^4-10*x^3+22*x^2-12*x) =
   x*(x-2)*(x^3-(10+v)*x^2+(16+8*v)*x-6*v) := by grind

theorem tilted (a b c d t : K) (ht : 2*t^2=1) :
    4*(a*b*t^2)*(c*d*t^2)=a*b*c*d := by grind

end Algebra

section Ordered
variable {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

theorem sq (x : K) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := mul_nonneg h h
    grind
  have := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

theorem hotBound (m n t : K) (input : m^2+n^2+t^2 ≤ 1) :
   2*(m*t) ≤ 1 ∧ -1 ≤ 2*(m*t) := by
  have := sq (m+t)
  have := sq (m-t)
  have := sq n
  grind

theorem maxAxis (m n t : K) (input : m^2+n^2+t^2 ≤ 1)
    (sat : 2*(m*t)=1) :
    m=t ∧ n=0 ∧ 2*m^2=1 := by
  have := sq (m-t)
  have := sq n
  have hm : m=t := by
    by_cases h : m<t
    · have := mul_pos (show 0 < t-m by grind) (show 0 < t-m by grind)
      grind
    by_cases h : t<m
    · have := mul_pos (show 0 < m-t by grind) (show 0 < m-t by grind)
      grind
    grind
  have hn : n=0 := by
    by_cases h : 0<n
    · have := mul_pos h h
      grind
    by_cases h : n<0
    · have := mul_pos (show 0 < -n by grind) (show 0 < -n by grind)
      grind
    grind
  grind

theorem perpendicular (m t z : K) (a : m^2+t^2=1)
    (b : m^2+t^2+2*z ≤ 1) (c : m^2+t^2-2*z ≤ 1) : z=0 := by grind

theorem rigidity (p u k q e : K) (hp : 0 < p)
    (lower : (1-e)*p ≤ q) (upper : q ≤ (1-k*u)*p) :
    k*u ≤ e := by
  by_cases h : k*u ≤ e
  · exact h
  have := mul_pos (show 0 < k*u-e by grind) hp
  grind

theorem pairedSquare (a b c : K) (pos : 0<a) (bound : b^2 ≤ 4*a*c) :
    0 ≤ a+b+c := by
  have := coefficient a b c
  have := sq (2*a+b)
  by_cases h : 0 ≤ a+b+c
  · exact h
  have := mul_pos pos (show 0 < -(a+b+c) by grind)
  grind

end Ordered

#print axioms fourSigns
#print axioms fourGap
#print axioms corner
#print axioms coefficient
#print axioms energy
#print axioms endpoint
#print axioms tilted
#print axioms sq
#print axioms hotBound
#print axioms maxAxis
#print axioms perpendicular
#print axioms rigidity
#print axioms pairedSquare
end ReturnHome19.Carrier
