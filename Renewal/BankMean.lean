module

public import BankBound

@[expose] public section

/-!
# Independent draws in the delayed bank model

The four types are positive fresh, positive spent, negative fresh and
negative spent. The following expectations use a PRODUCT sample of
three types. This is a drift model, not the exact finite stationary law.
Time is measured in offers per member. Readers recharge independently.
-/
namespace Collision.Bank

open Seed
set_option maxHeartbeats 2000000

/-- Numerators on the four target types. x and y are the numbers of
positive and negative readers in the sampling distribution. -/
def table (a b c d : Int) (g : Bool → Bool → Bool → Bool → Int) :=
  let x := a+b
  let y := c+d
  let row := fun l r =>
    a*g l r true false + b*g l r true true + c*g l r false false + d*g l r false true
  x*x*row true true + x*y*(row true false + row false true) + y*y*row false false

def deltaMag (l r t u : Bool) :=
  heading (contact l r ⟨t,false⟩ u).1.report - heading t
def deltaCross (l r t u : Bool) :=
  let step := contact l r ⟨t,false⟩ u
  heading step.1.report * step.2.toNat - heading t * u.toNat

theorem drift_table (a b c d : Int) :
    let x := a+b
    let y := c+d
    let z := 2*x*y
    let n := x+y
    let m := x-y
    let v := b+d
    let r := b-d
    table a b c d deltaMag = m*(z - 2*n*v) - 2*z*r ∧
    2*table a b c d work = n*z - 2*(n*n-z)*v ∧
    2*table a b c d deltaCross - table a b c d deltaMag = -(2*z*r) ∧
    2*table a b c d directed = m*(z-2*n*v) := by
  simp [table,deltaMag,deltaCross,directed,work,signed,flow,burn,heading,contact,write]
  repeat' first | constructor | renewal_poly

/-- m,v,r,z,p are scaled by a common denominator h. At a fixed point,
m is the mean sign, v the spent fraction, r the sign times spent moment,
z the probability of reader disagreement, p the spent input fraction.
Both readers renew, giving 2(p-v) and -2r+2pm in the last two drifts. -/
structure Fixed (h m v r z p : Int) : Prop where
  mag : m*(z-2*v) = 2*z*r
  charge : 2*(3*h-z)*v = 4*p*h+z*h
  crossMoment : (2*h+z)*r = 2*p*m
  shape : 2*h*z = h*h-m*m

def denom (h z : Int) := 2*h*h+4*h*z-z*z

theorem curve {h m v r z p : Int} (q : Fixed h m v r z p) (nz : m ≠ 0) :
    4*p*denom h z = z*(4*h*h-z*z) := by
  have a := q.mag
  have b := q.charge
  have c := q.crossMoment
  have e : m * (4*p*denom h z - z*(4*h*h-z*z)) =
      -(3*h-z)*(2*h+z)*(m*(z-2*v)-2*z*r)
      - m*(2*h+z)*(2*(3*h-z)*v - (4*p*h+z*h))
      - 2*z*(3*h-z)*((2*h+z)*r-2*p*m) := by
    unfold denom; renewal_poly
  rw [a,b,c] at e
  simp only [Int.sub_self,Int.mul_zero,Int.sub_zero] at e
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp e).resolve_left nz)

theorem threshold {h m v r z p : Int} (q : Fixed h m v r z p)
    (nz : m ≠ 0) (hz : 0 ≤ z) (hs : 0 < h) : 8*p < h := by
  have eq := curve q nz
  have a : (h-8*p)*denom h z = (h-2*z)*(2*h*h-z*z) := by
    have e : (h-8*p)*denom h z - (h-2*z)*(2*h*h-z*z) =
        -2*(4*p*denom h z - z*(4*h*h-z*z)) := by
      unfold denom; renewal_poly
    rw [eq,Int.sub_self,Int.mul_zero] at e
    omega
  have mm : 0 < m*m := by
    by_cases e : 0 < m
    · exact Int.mul_pos e e
    · rw [← Int.neg_mul_neg]; exact Int.mul_pos (by omega) (by omega)
  have e : h*(2*z) < h*h := by rw [Int.mul_left_comm,← Int.mul_assoc,q.shape]; omega
  have b : 2*z < h := by
    by_cases t : 2*z < h
    · exact t
    · have k := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp t) (Int.le_of_lt hs)
      omega
  have zz := Int.mul_self_le_mul_self hz (show z ≤ h by omega)
  have hh := Int.mul_pos hs hs
  have hz' := Int.mul_nonneg (Int.le_of_lt hs) hz
  have pos : 0 < denom h z := by
    unfold denom
    rw [Int.mul_assoc 2,Int.mul_assoc 4]
    omega
  have k : 0 < (h-2*z)*(2*h*h-z*z) :=
    Int.mul_pos (by omega) (by rw [Int.mul_assoc 2]; omega)
  by_cases t : 8*p < h
  · exact t
  · have d := Int.mul_le_mul_of_nonneg_right (show h-8*p ≤ 0 by omega) (Int.le_of_lt pos)
    rw [Int.zero_mul] at d
    omega

end Collision.Bank
