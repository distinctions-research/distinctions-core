module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Group
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Distinctions.ReturnChecks

/-- Arbitrary noncommuting invertible endpoint equipment. Scalars have been removed. -/
theorem square {G : Type*} [Group G] (a c b d ab cb cd ad : G) :
    (d * ad * a)⁻¹ * (d * cd * c) * (b * cb * c)⁻¹ * (b * ab * a)
      = a⁻¹ * (ad⁻¹ * cd * cb⁻¹ * ab) * a := by group

theorem area (x y z w t s : ℝ) :
    ((x/2+t-y/2)*z - (z/2+s-w/2)*x +
     x*(z/2+s+w/2) - z*(x/2+t+y/2)) = x*w-z*y := by ring

theorem finite_shift (a c p q : ℝ) :
    p*a-p*c+q*c-q*a=(q-p)*(c-a) := by ring

theorem isometry (u v x y a b : ℝ) :
    2*u*(v + a*x+b*y+(a^2+b^2)*u/2) - (x+a*u)^2 - (y+b*u)^2 =
    2*u*v-x^2-y^2 := by ring

theorem additive (u v x y a b c d : ℝ) :
    (v + a*x+b*y+(a^2+b^2)*u/2) + c*(x+a*u)+d*(y+b*u)+(c^2+d^2)*u/2 =
    v+(a+c)*x+(b+d)*y+((a+c)^2+(b+d)^2)*u/2 := by ring

theorem positiveGain (s r x y z : ℝ) (hs : 0 < s) (hr : 0 < r)
    (h : s^2-z*s=(x^2+y^2)/2) (k : r^2-z*r=(x^2+y^2)/2) : s=r := by
  have eq : (s-r)*(s+r-z) = 0 := by linear_combination h-k
  rcases mul_eq_zero.mp eq with cmp|bad
  · exact sub_eq_zero.mp cmp
  · have flip : s*r= - (x^2+y^2)/2 := by linear_combination s*bad-h
    nlinarith [mul_pos hs hr,sq_nonneg x,sq_nonneg y]

theorem variance (w v x y : ℝ) :
    2*(1-w)*(1/2-w*(1+x^2+y^2+v)/2)-(w*x)^2-(w*y)^2 =
    (1-w)^2-w*(1-w)*v-w*(x^2+y^2) := by ring

theorem centered (w v : ℝ) (hw : w < 1)
    (h : 0 ≤ (1-w)^2-w*(1-w)*v) : w*(1+v) ≤ 1 := by
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr bad)]

/-- Reduced 12-stream certificate after moving to the 10 dyad coordinates. -/
theorem threeRows (x y z a b c d e f : ℝ)
    (det : (c-a)*(f-b)-(d-b)*(e-a) ≠ 0)
    (p : x+a*y+b*z=0) (q : x+c*y+d*z=0) (r : x+e*y+f*z=0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have sy : ((c-a)*(f-b)-(d-b)*(e-a))*y = 0 := by
    linear_combination (f-b)*q - (d-b)*r + (d-f)*p
  have sz : ((c-a)*(f-b)-(d-b)*(e-a))*z = 0 := by
    linear_combination (c-a)*r - (e-a)*q + (e-c)*p
  have hy := (mul_eq_zero.mp sy).resolve_left det
  have hz := (mul_eq_zero.mp sz).resolve_left det
  exact ⟨by simpa [hy,hz] using p, hy, hz⟩

theorem concreteMinor :
    ((131638/334521:ℝ) - (-6089/211320)) * (-12577/392184 - 6089/36420) -
    (-263276/1044765 - 6089/36420) * (62885/607896 - (-6089/211320)) ≠ 0 := by
  norm_num

theorem fieldEquation (s r g t u χ Λ : ℝ)
    (law : s - r*g/4 = χ*(t-u*g/4)) (traceEq : r+χ*u=4*Λ) :
    s - r*g/2 + Λ*g = χ*t := by
  linear_combination law - (g/4)*traceEq


theorem skewDet (a b d z : ℝ) :
    (a*z)*d + (-b*z)*b = (a*d-b^2)*z := by ring

theorem focus (a b d : ℝ) :
    a^2+2*b^2+d^2+2*(a*d-b^2)=(a+d)^2 := by ring

theorem normalizedArea (x y z w : ℝ) :
    (x^2 + y^2) * (z^2 + w^2) - (x*z+y*w)^2 = (x*w-y*z)^2 := by ring

end Distinctions.ReturnChecks
