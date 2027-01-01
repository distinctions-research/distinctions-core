module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Two complementary decision sectors

The good sector fractions are a and b. The branch errors e and f
differ by the opposite imbalance. Eliminating that difference lets
one use Cauchy–Schwarz in three real coordinates.
-/

namespace Distinctions.Observer.Transfer

private theorem dot {d u v w t : ℝ}
    (h : d^2 + u^2 + u^2 = 1) (k : d^2 + v^2 + w^2 = t) :
    d^2 + u*v + u*w ≤ Real.sqrt t := by
  have eq : (d^2 + u*v + u*w)^2 + (d*v-u*d)^2 + (d*w-u*d)^2 + (u*w-u*v)^2 =
      (d^2 + u^2 + u^2) * (d^2 + v^2 + w^2) := by ring
  rw [h,k,one_mul] at eq
  apply Real.le_sqrt_of_sq_le
  rw [← eq]
  exact le_trans (le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _))) (le_add_of_nonneg_right (sq_nonneg _))

private theorem combine {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Real.sqrt (2*p*q) * Real.sqrt (2*p*r) = 2*p * Real.sqrt (q*r) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*p*q),
    show 2*p*q*(2*p*r) = (2*p)^2 * (q*r) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

theorem scalar {a b e f x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : a + b = 1) (ht : b - e = a - f)
    (hx : x ≤ (a + Real.sqrt (b*e))^2) (hy : y ≤ (b + Real.sqrt (a*f))^2) :
    (x+y)/2 ≤ (1 + Real.sqrt (e+f))^2/4 := by
  have hu : (a-b)^2 + Real.sqrt (2*a*b)^2 + Real.sqrt (2*a*b)^2 = 1 := by
    rw [Real.sq_sqrt (by positivity)]
    linear_combination (a+b+1)*hs
  have hv : (a-b)^2 + Real.sqrt (2*a*e)^2 + Real.sqrt (2*b*f)^2 = e+f := by
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linear_combination (e+f)*hs - (a-b)*ht
  have h := dot hu hv
  rw [combine ha hb, show 2*a*b = 2*b*a by ring, combine hb ha] at h
  have k : 4*a*b + 2*b*e + 2*a*f = 1 + e + f := by
    linear_combination (a+b+1+e+f)*hs + (a-b)*ht
  nlinarith only [hx,hy,h,k,Real.sq_sqrt (mul_nonneg hb he),Real.sq_sqrt (mul_nonneg ha hf),
    Real.sq_sqrt (add_nonneg he hf)]

end Distinctions.Observer.Transfer
