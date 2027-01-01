module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull

/-!
# The two-deletion Carathéodory number

Bárány and Kalai, *Helly-type Problems*, §7.3, Problem 7.4
(arXiv:2108.08804, p. 32) ask for f(d, 2) and f(3, k).
This entry determines the first function for every positive dimension.

In real Euclidean d-space, suppose a given point stays inside the convex hull
of a finite set even when any two points are lost. How small a subset can
certify that same property? The target is arbitrary. Points are distinct.
The coordinate type can be any finite type of cardinality d, including Fin d.
-/

@[expose] public section
namespace Distinctions.TwoDeletions

/-- A target in the convex hull of the surviving points for every deletion
of at most two points. The ground set contains no repeated elements. -/
def survivesTwo {I : Type} [Fintype I] (S : Finset (EuclideanSpace ℝ I))
    (p : EuclideanSpace ℝ I) : Prop :=
  ∀ D ⊆ S, D.card ≤ 2 → p ∈ convexHull ℝ ((↑S : Set (EuclideanSpace ℝ I)) \ ↑D)

/-- Uniform certificate sizes for arbitrary finite sets and arbitrary targets. -/
def setCertificates (d : ℕ) : Set ℕ :=
  {m | ∀ (I : Type) [Fintype I], Fintype.card I = d →
    ∀ (S : Finset (EuclideanSpace ℝ I)) (p : EuclideanSpace ℝ I), survivesTwo S p →
      ∃ T ⊆ S, T.card ≤ m ∧ survivesTwo T p}

/-- The least universal size equals the larger of the simplex and split
construction sizes. Here a is the ceiling of 2(d+2)/3. The theorem gives
both a sufficient bound and the impossibility of a smaller one. -/
theorem barany_kalai_two {d : ℕ} (hd : 1 ≤ d) :
    IsLeast (setCertificates d)
      (let a := (2 * (d + 2) + 2) / 3
       max (3 * (d + 1)) (a + (d + 2 - a) * Nat.choose a 2)) := by
  sorry

end Distinctions.TwoDeletions
