module

public import Spacetime.G25
public import Spacetime.Triangles

/-! A sharp nonzero witness for G25. The joint law matters even with
identical uniform marginals. -/
@[expose] public section
noncomputable section
namespace G25
def signBit (b : Bool) : ℝ := if b then 1 else -1

theorem three_couplings :
    mean (fun a => (U signBit signBit a)^2) = 4 ∧
    mean (fun a => mean fun b => (D signBit signBit a b)^2) = 2 ∧
    mean (fun a => (D signBit signBit a (!a))^2) = 0 ∧
    Function.Bijective Bool.not := by
  have h : Function.Bijective Bool.not :=
    Function.Involutive.bijective (by intro x; cases x <;> rfl)
  refine ⟨?_, ?_, ?_, h⟩ <;> norm_num [mean, U, D, signBit]

theorem optimal_factor (k : ℝ)
    (bound : ∀ F G : Bool → ℝ, mean (fun a => (U F G a)^2) ≤
      k * mean (fun a => mean fun b => (D F G a b)^2)) : 2 ≤ k := by
  have h := bound signBit signBit
  rw [three_couplings.1, three_couplings.2.1] at h
  linarith
end G25
