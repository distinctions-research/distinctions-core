module

public import Spacetime.D30Closure
public import Spacetime.Triangles

/-! Equality in D30's rerouting test is insufficient, even for symmetric
nonnegative weights with nested support. The example allows a loop. -/
@[expose] public section
namespace Closure
noncomputable section

def links (i j : Bool) : ℝ := if i || j then 1 else 0
def loopAtEnd (i j : Bool) : ℝ := if i && j then 1 else 0

theorem sharp :
    (∀ i j, 0 ≤ loopAtEnd i j ∧ loopAtEnd i j ≤ links i j ∧
      links i j = links j i ∧ loopAtEnd i j = loopAtEnd j i) ∧
    0 < links false true * loopAtEnd true true ∧
    |paths links loopAtEnd false true - paths loopAtEnd links false true| =
      links false true * loopAtEnd true true ∧
    ¬ ∃ v, 0 < loopAtEnd false v ∧ 0 < links v true := by
  constructor
  · intro i j
    cases i <;> cases j <;> simp [links, loopAtEnd]
  · simp [paths, links, loopAtEnd]
end
end Closure
