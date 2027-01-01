module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section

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
