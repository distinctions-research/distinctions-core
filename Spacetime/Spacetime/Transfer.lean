module

public import Std

@[expose] public section

/-!
Finite algebra checks only. The sign test, spectral limit, prepared medium
and asymptotic expansion in Blind_Transfer.md are separate written arguments.
-/
namespace Transfer

/-- A two-site Hermitian block with diagonal x,y and upper entry u+iv.
The equations express that it kills the equal-amplitude tag in a fixed gauge. -/
theorem block (x y u v : Rat) (row1 : x + u = 0)
    (row2 : y + u = 0) (phase : v = 0) :
    y = x ∧ u = -x ∧ v = 0 := by grind

/-- Disallowing occupation of a site and compressing the original form
charges the amplitude on the other endpoint. -/
theorem penalty (c t : Rat) : c * ((t-0)*(t-0)) = c*t*t := by grind

/-- The reduced system [a,g;g,b] q = 1 has total response as stated.
No denominator is canceled in this identity. -/
theorem reduced (a b g x y : Rat)
    (h₁ : a*x + g*y = 1) (h₂ : g*x + b*y = 1) :
    (a*b-g*g)*(x+y) = a+b-2*g := by
  calc
    _ = (b-g)*(a*x+g*y) + (a-g)*(g*x+b*y) := by grind
    _ = _ := by rw [h₁,h₂]; grind

/-- With isolated response 1/a and 1/b, the connected numerator after
multiplication by a*b times the determinant is negative for 0 < g < a,b. -/
def numerator (a b g : Rat) : Rat :=
  a*b*(a+b-2*g) - (a+b)*(a*b-g*g)

theorem identity (a b g : Rat) :
    numerator a b g = -(g*(a*(b-g)+b*(a-g))) := by unfold numerator; grind

theorem correction (a b g : Rat) :
    numerator a b g + 2*g*(a*b-g*g) = g*g*((a-g)+(b-g)) := by
  unfold numerator; grind

theorem strict (a b g : Rat) (hg : 0 < g) (ha : g < a) (hb : g < b) :
    0 < a*b*(a*b-g*g) ∧
    numerator a b g < 0 ∧
    0 < numerator a b g + 2*g*(a*b-g*g) := by
  have pa : 0 < a := by grind
  have pb : 0 < b := by grind
  have da : 0 < a-g := by grind
  have db : 0 < b-g := by grind
  have pos₁ := Rat.mul_pos pa db
  have pos₂ := Rat.mul_pos pb da
  have pos₃ := Rat.mul_pos hg da
  have det : 0 < a*b-g*g := by
    have h : a*b-g*g = a*(b-g)+g*(a-g) := by grind
    grind
  refine ⟨Rat.mul_pos (Rat.mul_pos pa pb) det, ?_, ?_⟩
  · rw [identity]
    have h := Rat.mul_pos hg (show 0 < a*(b-g)+b*(a-g) by grind)
    grind
  · rw [correction]
    exact Rat.mul_pos (Rat.mul_pos hg hg) (by grind)

#print axioms block
#print axioms penalty
#print axioms reduced
#print axioms identity
#print axioms correction
#print axioms strict
end Transfer
