module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Algebra after the analytic reduction. y is sin k, z is a real energy
away from the pole in the two slope identities. No formal limit claims. -/
namespace TwoDirections
noncomputable section

def front (y : ℝ) : ℝ := y * (10 - 6*y) / (9 - 3*y)
def back (y : ℝ) : ℝ := y * (10 + 6*y) / (9 + 3*y)

theorem deficit (y : ℝ) (hy : y ≤ 1) :
    2/3 - front y = 2 * (1-y)^2 / (3-y) := by
  unfold front
  have h : 0 < 9 - 3*y := by linarith
  have h' : 0 < 3-y := by linarith
  field_simp
  ring

theorem reverse_deficit (y : ℝ) (hy : 0 ≤ y) :
    4/3 - back y = 2 * (1-y)*(2+y) / (3+y) := by
  unfold back
  have h : 0 < 9 + 3*y := by linarith
  have h' : 0 < 3+y := by linarith
  field_simp
  ring

theorem front_edge (y : ℝ) (hy : y ≤ 1) : front y ≤ 2/3 := by
  rw [← sub_nonneg, deficit y hy]
  exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)

theorem back_edge (y : ℝ) (hl : 0 ≤ y) (hy : y ≤ 1) : back y ≤ 4/3 := by
  rw [← sub_nonneg, reverse_deficit y hl]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)

theorem attained : front 1 = 2/3 ∧ back 1 = 4/3 := by
  norm_num [front, back]

theorem independent {t u a h : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hs : t^2 + a^2 = h^2) (hr : u^2 + a^2 = h^2) : t = u := by
  have e : (t - u)*(t + u) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with e | e <;> linarith

theorem reflection {x r s t c : ℝ} :
    (x + s^2 - r^2)^2 - 4*(s^2*x + t*c) =
    (x + r^2 - s^2)^2 - 4*(r^2*x + t*c) := by
  ring

theorem slope_difference {z v r s R : ℝ} (hn : z ≠ v) :
    ((z*(z-v)+s^2-r^2+R)/(2*(z-v))) -
    ((z*(z-v)+r^2-s^2+R)/(2*(z-v))) =
    (s^2-r^2)/(z-v) := by
  have h : z - v ≠ 0 := sub_ne_zero.mpr hn
  field_simp
  ring

theorem upper_test {c d e x y : ℝ} :
    c*((c+d)*x^2+c*y^2-2*(c+e)*x*y) =
      (c*y-(c+e)*x)^2+(c*(c+d)-(c+e)^2)*x^2 := by
  ring

end
end TwoDirections

#print axioms TwoDirections.deficit
#print axioms TwoDirections.reverse_deficit
#print axioms TwoDirections.front_edge
#print axioms TwoDirections.back_edge
#print axioms TwoDirections.attained
#print axioms TwoDirections.independent
#print axioms TwoDirections.reflection
#print axioms TwoDirections.slope_difference
#print axioms TwoDirections.upper_test
