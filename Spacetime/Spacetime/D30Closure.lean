module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# D30. Local rerouting forced by a small commutator

The proof only needs entrywise positivity. It therefore applies to directed
weights as well as symmetric adjacency, with no uniqueness of intermediates.
A and B are unbundled real matrices. If support(B) is contained in support(A),
every returned walk is also an A-walk.
-/

namespace Closure
open Finset

variable {V : Type*} [Fintype V]
variable (A B : V → V → ℝ)

noncomputable def paths (x z : V) : ℝ := ∑ y, A x y * B y z

def Commutes : Prop := ∀ x z, paths A B x z = paths B A x z

theorem contribution (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (x y z : V) : A x y * B y z ≤ paths A B x z := by
  exact single_le_sum (f := fun i => A x i * B i z)
    (fun i _ => mul_nonneg (hA x i) (hB i z)) (mem_univ y)

theorem none_return (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {x z : V} (hn : ¬ ∃ v, 0 < B x v ∧ 0 < A v z) :
    paths B A x z = 0 := by
  apply sum_eq_zero
  intro v _
  by_cases hb : 0 < B x v
  · have ha : A v z = 0 :=
      le_antisymm (le_of_not_gt (fun hp => hn ⟨v, hb, hp⟩)) (hA v z)
    rw [ha, mul_zero]
  · rw [le_antisymm (le_of_not_gt hb) (hB x v), zero_mul]

/-- If there is no reversed-color walk, one forward product lower bounds
the corresponding commutator entry, with sign. -/
theorem obstruction (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {x y z : V} (hn : ¬ ∃ v, 0 < B x v ∧ 0 < A v z) :
    A x y * B y z ≤ paths A B x z - paths B A x z := by
  rw [none_return A B hA hB hn, sub_zero]
  exact contribution A B hA hB x y z

theorem reroute_small (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {x y z : V}
    (he : |paths A B x z - paths B A x z| < A x y * B y z) :
    ∃ v, 0 < B x v ∧ 0 < A v z := by
  by_contra hn
  exact (not_le_of_gt he) ((obstruction A B hA hB hn).trans (le_abs_self _))

theorem reroute (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hc : Commutes A B) {x y z : V} (hxy : 0 < A x y) (hyz : 0 < B y z) :
    ∃ v, 0 < B x v ∧ 0 < A v z := by
  apply reroute_small A B hA hB (y := y)
  rw [hc x z, sub_self, abs_zero]
  exact mul_pos hxy hyz

/-- If B is supported on edges and vanishes on the inlet, the witness
must be a different intermediate vertex of an actual two-step A-walk. -/
theorem alternate (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hsub : ∀ i j, 0 < B i j → 0 < A i j) (hc : Commutes A B)
    {x y z : V} (hxy : 0 < A x y) (hyz : 0 < B y z) (hzero : B x y = 0) :
    ∃ v, v ≠ y ∧ 0 < B x v ∧ 0 < A x v ∧ 0 < A v z := by
  obtain ⟨v,hv,hz⟩ := reroute A B hA hB hc hxy hyz
  exact ⟨v, fun e => (ne_of_gt hv) (e.symm ▸ hzero), hv, hsub x v hv, hz⟩

/-- Robust even with leakage on the first edge.  If the original forward
product exceeds the reverse product on this same walk by more than the
entrywise error, the reversed-color walk needs another intermediate. -/
theorem alternate_small (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {x y z : V}
    (he : |paths A B x z - paths B A x z| < A x y * B y z - B x y * A y z) :
    ∃ v, v ≠ y ∧ 0 < B x v ∧ 0 < A v z := by
  by_contra hn
  have hr : paths B A x z = B x y * A y z := by
    unfold paths
    apply sum_eq_single_of_mem y (mem_univ _)
    intro v _ hv
    by_cases hb : 0 < B x v
    · have ha : A v z = 0 :=
        le_antisymm (le_of_not_gt (fun hp => hn ⟨v, hv, hb, hp⟩)) (hA v z)
      rw [ha, mul_zero]
    · rw [le_antisymm (le_of_not_gt hb) (hB x v), zero_mul]
  rw [hr] at he
  exact (not_le_of_gt he)
    ((sub_le_sub (contribution A B hA hB x y z) le_rfl).trans (le_abs_self _))

#print axioms alternate_small
#print axioms obstruction
#print axioms reroute_small
#print axioms reroute
#print axioms alternate

end Closure
