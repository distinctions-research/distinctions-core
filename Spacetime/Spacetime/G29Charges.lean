module

public import Spacetime.Triangles
public import Mathlib.Tactic.LinearCombination

/-! G29 Motion §3. Exact two-charge reduction and sign of the interaction.
No error estimates for the underlying gas enter these identities. -/
@[expose] public section
namespace G29

theorem solve (a b j x y : ℝ) (hx : x = a*(1-j*y)) (hy : y = b*(1-j*x)) :
    (1-a*b*j^2)*x = a*(1-b*j) ∧ (1-a*b*j^2)*y = b*(1-a*j) := by
  constructor
  · linear_combination hx - a*j*hy
  · linear_combination hy - b*j*hx

def expansion (a b j : ℝ) := a+b-2*a*b*j+a*b*(a+b)*j^2

theorem remainder (a b j x y : ℝ) (hx : x = a*(1-j*y)) (hy : y = b*(1-j*x)) :
    (1-a*b*j^2)*(x+y-expansion a b j) = a^2*b^2*j^3*((a+b)*j-2) := by
  obtain ⟨u,v⟩ := solve a b j x y hx hy
  unfold expansion
  linear_combination u + v

theorem attraction (a b j x y : ℝ) (hx : x = a*(1-j*y)) (hy : y = b*(1-j*x))
    (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) (h : (a+b)*j < 2) :
    x+y < a+b := by
  obtain ⟨u,v⟩ := solve a b j x y hx hy
  have det : 0 < 1-a*b*j^2 := by
    nlinarith [sq_nonneg (a*j-b*j), mul_pos (sub_pos.mpr h) (show 0 < 2+(a+b)*j by positivity)]
  apply lt_of_mul_lt_mul_left _ det.le
  linarith only [u,v,mul_pos (show 0 < a*b*j by positivity) (sub_pos.mpr h)]

/-- At a singular coupling the same equations need not identify each charge. -/
theorem singular (t : ℝ) : t = 1*(1-1*(1-t)) ∧ 1-t = 1*(1-1*t) := by
  constructor <;> ring
end G29
