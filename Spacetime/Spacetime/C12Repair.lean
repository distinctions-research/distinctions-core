module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Distinctions.Recursion.C12

theorem unordered {x y a b : ℤ} (hs : x+y=a+b) (ht : x*x+y*y=a*a+b*b) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have he : 2*((x-a)*(x-b))=0 := by
    linear_combination ht + (x-y-a-b)*hs
  have hp : (x-a)*(x-b)=0 := by linarith
  rcases mul_eq_zero.mp hp with ha|hb
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem wake {left right left' right' : ℤ} (h : left'+right'=left+right)
    (live enrolled : ℤ) :
    (live-left-right)+(enrolled+left'+right')=live+enrolled := by linarith

theorem bridge (a b c d : ℝ) :
    8*(a*b+a*c+a*d+b*c+b*d+c*d) ≤ 3*(a+b+c+d)^2 := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

theorem isolationStep {N k x y z : ℝ}
    (row : (k-1)*x+(N-2*k)*z=0) (coset : y=x+k*z) :
    (N-2*k)*y=(N-k*(k+1))*x := by
  linear_combination (N-2*k)*coset + k*row

theorem triadCost (k : ℝ) :
    (k+1)*k*(k-1)-k*(k-1)*(k-2)=3*k*(k-1) := by ring

theorem balance (x y m : ℝ) :
    (x-m)^2+(y-m)^2 - 2*((x+y)/2-m)^2=(x-y)^2/2 := by ring

theorem gramStep {A D E a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : c ≤ 1/2)
    (step : E ≤ a*A+c*D) (prev : D ≤ 4*a) (bound : A ≤ 2) : E ≤ 4*a := by
  nlinarith [mul_le_mul_of_nonneg_left prev hc,mul_le_mul_of_nonneg_left bound ha,
    mul_le_mul_of_nonneg_right h ha]

end Distinctions.Recursion.C12
#print axioms Distinctions.Recursion.C12.unordered
#print axioms Distinctions.Recursion.C12.wake
#print axioms Distinctions.Recursion.C12.bridge
#print axioms Distinctions.Recursion.C12.isolationStep
#print axioms Distinctions.Recursion.C12.triadCost
#print axioms Distinctions.Recursion.C12.balance
#print axioms Distinctions.Recursion.C12.gramStep
