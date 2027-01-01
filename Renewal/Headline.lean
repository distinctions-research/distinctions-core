module

public import UniformService
public import ContinuationBound
public import R67Chain
public import FinalChain
public import SharedCycle
public import SafeStrip
public import ConeDelivery
public import Fifteen
public import ArrowSharp
public import PastCarry
public import DenseForce
public import WorkService
public import WitnessBit

@[expose] public section

/-! Finite steps of the simultaneous work and turnover argument.
The choice of table does not affect the squared missing weight.
The two permanent banks can have unrelated old contents. -/
namespace Headline
open Vacancy UniformService R67

theorem table_and_banks {n : Nat} (hn : 3 ≤ n) (k x y : Int)
    (side b c whiteHit : Bool) (job receipt : Bool × Bool) :
    (total (fun i => outGap y i * outGap y i) n +
     total (fun j => inGap n (state n k) x j * inGap n (state n k) x j) n = x*x+y*y) ∧
    parity (push (evenOdd side b c whiteHit).1 job) = (whiteHit ^^ parity job) ∧
    parity (push (evenOdd side b c whiteHit).2 receipt) = (whiteHit ^^ parity receipt) :=
  ⟨at_every_table hn k x y, acts_and_checks side b c whiteHit job receipt⟩

/-- Finite Cauchy estimate for the sequence of lost vectors after taking
twice the real inner product with the initial vector. The two hypotheses
are the scalar consequences of projection and telescoping, respectively. -/
theorem sequential {failure overlap errorSum : Int}
    (positive : 0 ≤ failure) (tel : failure ≤ overlap)
    (cs : overlap*overlap ≤ failure*(4*errorSum)) :
    failure ≤ 4*errorSum ∨ failure = 0 := by
  by_cases h : failure = 0
  · exact Or.inr h
  have h1 : failure*failure ≤ failure*overlap := Int.mul_le_mul_of_nonneg_left tel positive
  have h2 : failure*overlap ≤ overlap*overlap := Int.mul_le_mul_of_nonneg_right tel (by omega)
  left
  apply Classical.byContradiction
  intro bad
  have := Int.mul_lt_mul_of_pos_left (show 4*errorSum < failure by omega)
    (show 0 < failure by omega)
  omega

/-- For positive trial count t, a per-date upper bound a and t checks,
the error is at most 4 t a, with no independence assumption. -/
theorem audit_bound {failure overlap errorSum t a : Int}
    (positive : 0 ≤ failure) (tel : failure ≤ overlap)
    (cs : overlap*overlap ≤ failure*(4*errorSum))
    (low : 0 ≤ errorSum) (high : errorSum ≤ t*a) :
    failure ≤ 4*(t*a) := by
  rcases sequential positive tel cs with h|h <;> omega

end Headline
