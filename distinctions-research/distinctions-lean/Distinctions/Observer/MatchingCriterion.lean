module

public import Distinctions.Observer.MatchingRate
public import Distinctions.Observer.PairingEntropy

@[expose] public section

/-!
# When do hidden pairings have sublinear mixture entropy?

For fixed local alphabet size at least two, three tests give the same answer.
The tests concern all probability weights, a Hamming cover at each fixed
positive relative radius, and the dimension of the exact span. A fourth test
only needs purities of uniform subfamilies. These are statements about the
Bell vectors. Implementing a gate on them is a separate question.
-/

noncomputable section
namespace Distinctions.Observer.MatchingRate

open Finset Equiv Filter Pairing

variable (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]

/-- Uniform rate bound over all probability laws on the allowed matchings. -/
def SmallEntropy (F : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ w : Perm (Fin n) → ℝ, (∀ π ∈ F n, 0 ≤ w π) → (∑ π ∈ F n, w π) = 1 →
      entropy D (F n) w ≤ ε * n

theorem entropy_of_span {F : Family} (h : SmallSpan D F) : SmallEntropy D F := by
  intro ε he
  filter_upwards [h ε he] with n hn
  intro w hw hs
  apply (entropy_le D hw hs
    (Submodule.span ℝ ((bell (D := D)) '' (F n : Set (Perm (Fin n)))))
    (fun π hπ => Submodule.subset_span ⟨π,hπ,rfl⟩)).trans
  change Real.log (width D (F n)) ≤ ε * n
  by_cases hz : width D (F n) = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    positivity
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr hn

theorem collision_of_entropy {F : Family} (h : SmallEntropy D F) : SmallCollision D F := by
  intro ε he
  filter_upwards [h ε he] with n hn
  exact purity_of_entropy D hn

theorem entropy_iff_cover (hd : 2 ≤ Fintype.card D) (F : Family) :
    SmallEntropy D F ↔ SmallCovers F :=
  ⟨fun h => covers_of_collision D hd (collision_of_entropy D h),
   fun h => entropy_of_span D (span_of_covers D h)⟩

theorem entropy_iff_span (hd : 2 ≤ Fintype.card D) (F : Family) :
    SmallEntropy D F ↔ SmallSpan D F :=
  (entropy_iff_cover D hd F).trans (cover_iff_span D hd F)

theorem entropy_iff_collision (hd : 2 ≤ Fintype.card D) (F : Family) :
    SmallEntropy D F ↔ SmallCollision D F :=
  ⟨collision_of_entropy D,
   fun h => (entropy_iff_cover D hd F).mpr (covers_of_collision D hd h)⟩

end Distinctions.Observer.MatchingRate
