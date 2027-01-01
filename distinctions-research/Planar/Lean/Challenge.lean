module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The first transition in the planar frame potential

Consider `N = 2q + 1` unit vectors in the real plane, allowing repetitions.
For each positive exponent `p`, minimize the sum of absolute inner products
raised to `p`. Our sum counts ordered pairs and includes the diagonal. For
unit vectors it equals `N` plus twice the sum over unordered distinct pairs,
so both conventions have the same minimizers and the same first transition.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Distinctions

/-- Ordered frame potential at exponent `p`. The vector at `i` is `(x i, y i)`. -/
def E (q : ℕ) (p : ℝ) (x y : Fin (2*q+1) → ℝ) : ℝ :=
  ∑ i, ∑ j, |x i * x j + y i * y j| ^ p

/-- For positive `p`, repeating two orthogonal unit vectors `q` and `q+1` times
attains the ordered potential `q² + (q+1)²`. This predicate says every
configuration of unit vectors has at least that potential. Ties are allowed. -/
def Optimal (q : ℕ) (p : ℝ) : Prop :=
  ∀ x y : Fin (2*q+1) → ℝ, (∀ i, (x i)^2 + (y i)^2 = 1) →
    ((q:ℝ)^2 + (q+1:ℝ)^2) ≤ E q p x y

/-- The first critical exponent for `2q+1` vectors, defined as the supremum
of the upper endpoints of open intervals starting at zero on which the
repeated orthogonal configuration is optimal. Nonpositive endpoints
pass vacuously because no positive exponent lies below them. -/
def critical (q : ℕ) : ℝ :=
  sSup {p : ℝ | ∀ u : ℝ, 0 < u → u < p → Optimal q u}

/-- Conjecture 3.3 of Ben-Av et al. (arXiv:2212.04444).
For odd sizes starting at three, the first transition increases strictly
with size and converges to two. -/
theorem ben_av_conjecture_3_3 :
    StrictMonoOn critical (Set.Ici 1) ∧ Tendsto critical atTop (𝓝 2) := by
  sorry

/-- For odd `N = 2q+1`, multiplying the gap to two by `N` gives a limit
of one over the natural logarithm of two. -/
theorem critical_first_order :
    Tendsto (fun q : ℕ => (2*(q:ℝ)+1)*(2-critical q)) atTop (𝓝 (1/Real.log 2)) := by
  sorry

end Distinctions
