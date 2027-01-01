module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# Continuous-time quantum walks on permutations

Gerhardt and Watrous (arXiv:quant-ph/0305182, §4) ask whether the
limiting time average stays a constant distance from uniform.
The statements below allow arbitrary real weights on conjugacy
classes at each size. A single-class indicator gives the corresponding
Cayley adjacency matrix. We measure in the permutation basis.
-/

open Equiv Finset Filter Topology
noncomputable section
namespace ShuffleWalk

section FiniteGroup

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The Hamiltonian with entry f(x⁻¹ y) in row x and column y. -/
def hamiltonian (f : G → ℝ) : Matrix G G ℂ :=
  Matrix.of fun x y => (f (x⁻¹ * y) : ℂ)

/-- The matrix exponential exp(itH) at real time t. -/
def evolution (f : G → ℝ) (t : ℝ) : Matrix G G ℂ :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • hamiltonian f)

/-- The amplitude at x for a walk started at the identity. -/
def amp (f : G → ℝ) (t : ℝ) (x : G) : ℂ := evolution f t x 1

/-- Average the probability at g over the interval from 0 to T, for T positive. -/
def avgProb (f : G → ℝ) (T : ℝ) (g : G) : ℝ :=
  (∫ t in (0 : ℝ)..T, ‖amp f t g‖ ^ 2) / T

/-- The coordinatewise limit of the averages. The first theorem includes
convergence to this value, so no existence hypothesis is needed. -/
def limitProb (f : G → ℝ) (g : G) : ℝ :=
  limUnder atTop (fun T : ℝ => avgProb f T g)

end FiniteGroup

section Distance

variable {G : Type*} [Fintype G]

/-- Total variation distance in the half-ℓ¹ convention. -/
def tv (p q : G → ℝ) : ℝ := (∑ g, |p g - q g|) / 2

/-- Equal mass on each point of a nonempty finite set. -/
def uniform (G : Type*) [Fintype G] : G → ℝ := fun _ => 1 / (Fintype.card G : ℝ)

end Distance

section Permutations

variable (A : Type*) [Fintype A] [DecidableEq A]

/-- The alternating subgroup as a finite set of permutations. -/
def evenSet : Finset (Perm A) := univ.filter fun g => Perm.sign g = 1

/-- Uniform mass on the even permutations, extended by zero. -/
def evenUniform (g : Perm A) : ℝ :=
  if Perm.sign g = 1 then 1 / ((evenSet A).card : ℝ) else 0

end Permutations

/-- Assign the real weight f to a permutation's multiset of cycle lengths,
omitting fixed points. At a given size this determines its conjugacy class. -/
def kernel {A : Type*} [Fintype A] [DecidableEq A]
    (f : Multiset ℕ → ℝ) (g : Perm A) : ℝ := f g.cycleType

namespace Palomar

/-- At each fixed size the Cesàro average from the identity converges.
As size grows, its distance tends to one against both uniform laws. -/
theorem gerhardt_watrous (f : ℕ → Multiset ℕ → ℝ) :
    (∀ (n : ℕ) (g : Perm (Fin n)),
      Tendsto (fun T : ℝ => avgProb (kernel (f n)) T g)
        atTop (𝓝 (limitProb (kernel (f n)) g))) ∧
    Tendsto (fun n => tv (limitProb (kernel (f n))) (uniform (Perm (Fin n))))
      atTop (𝓝 1) ∧
    Tendsto (fun n => tv (limitProb (kernel (f n))) (evenUniform (Fin n)))
      atTop (𝓝 1) := by
  sorry

/-- For any sequence of point launches, even the infimum over real
measurement times tends to maximum distance from uniform on all permutations. -/
theorem best_time (f : ℕ → Multiset ℕ → ℝ) (a : (n : ℕ) → Perm (Fin n)) :
    Tendsto (fun n => ⨅ t : ℝ,
      tv (fun g => ‖evolution (kernel (f n)) t g (a n)‖ ^ 2) (uniform (Perm (Fin n))))
      atTop (𝓝 1) := by
  sorry

/-- For the identity launch, averaging over any positive horizon at
each size still yields distance tending to one from uniform on the full group. -/
theorem every_horizon (f : ℕ → Multiset ℕ → ℝ) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) :
    Tendsto (fun n => tv (avgProb (kernel (f n)) (T n)) (uniform (Perm (Fin n))))
      atTop (𝓝 1) := by
  sorry

end Palomar
end ShuffleWalk
