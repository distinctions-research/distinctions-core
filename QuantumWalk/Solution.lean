module

public import QuantumShuffle

public section

/-!
# Separation from uniform for symmetric-group walks

The original theorems use the signed characters of subset stabilizers
to bound the probability of a long cycle, uniformly in time. They also
prove existence of the limiting law from the finite spectral theorem.
-/

open Equiv Filter Topology
namespace ShuffleWalk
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
  exact ShuffleWalk.gerhardt_watrous f

/-- For any sequence of point launches, even the infimum over real
measurement times tends to maximum distance from uniform on all permutations. -/
theorem best_time (f : ℕ → Multiset ℕ → ℝ) (a : (n : ℕ) → Perm (Fin n)) :
    Tendsto (fun n => ⨅ t : ℝ,
      tv (fun g => ‖evolution (kernel (f n)) t g (a n)‖ ^ 2) (uniform (Perm (Fin n))))
      atTop (𝓝 1) := by
  exact ShuffleWalk.best_time f a

/-- For the identity launch, averaging over any positive horizon at
each size still yields distance tending to one from uniform on the full group. -/
theorem every_horizon (f : ℕ → Multiset ℕ → ℝ) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) :
    Tendsto (fun n => tv (avgProb (kernel (f n)) (T n)) (uniform (Perm (Fin n))))
      atTop (𝓝 1) := by
  exact ShuffleWalk.every_horizon f T hT

end Palomar
end ShuffleWalk
