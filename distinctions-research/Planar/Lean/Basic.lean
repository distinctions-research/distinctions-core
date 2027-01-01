import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! The full ordered frame potential, with diagonal included. -/
noncomputable section
namespace Distinctions

def E (q : ℕ) (p : ℝ) (x y : Fin (2*q+1) → ℝ) : ℝ :=
  ∑ i, ∑ j, |x i * x j + y i * y j| ^ p

def Optimal (q : ℕ) (p : ℝ) : Prop :=
  ∀ x y : Fin (2*q+1) → ℝ, (∀ i, (x i)^2 + (y i)^2 = 1) →
    ((q:ℝ)^2 + (q+1:ℝ)^2) ≤ E q p x y

/-- Supremum of the initial interval in the planar conjecture. -/
def critical (q : ℕ) : ℝ :=
  sSup {p : ℝ | ∀ u : ℝ, 0 < u → u < p → Optimal q u}

end Distinctions
