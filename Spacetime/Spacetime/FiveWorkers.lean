module

public import Spacetime.Cyclic
public import Spacetime.Pin
public import Spacetime.Mirror

/-!
# Five workers and one surviving answer

A single permission bit and the specified motion leave no nontrivial
commuting operation at either unequal load. The fourth moment isolates
one coordinate. Its orbit under the two operators spans the full space.

Both success operators below act on the whole 60-dimensional input sector.
Each may have its own output spaces. A failed handover must keep the two
old answers perfectly distinguishable. No premise concerns minors,
numerical enclosures, a launch distribution, or a common delivery time.
-/

@[expose] public section
noncomputable section
namespace Workers
open Matrix Retry
open scoped ComplexOrder MatrixOrder

/-- The retained bit answers a question about the actual central reversal. -/
theorem bit_iff_move : ∀ x : Site, changes x = true ↔ spin (step 2 x) ≠ spin x := by
  decide +kernel

theorem joint13 : ScalarJoint (H 1 3) bit := by
  intro E h p
  obtain ⟨c,hc⟩ := Pin.pin E h p
  exact ⟨c, Cyclic.scalar h p hc⟩

theorem joint31 : ScalarJoint (H 3 1) bit := Mirror.reverse_joint 1 3 joint13

theorem joint_iff {a b : ℤ} (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) :
    ScalarJoint (H a b) bit ↔ a ≠ b := by
  constructor
  · intro h same
    subst b
    exact Mirror.equal_loads _ h
  · intro ne
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (ne rfl).elim
    · exact joint13
    · exact joint31
    · exact (ne rfl).elim

/-- Among the two requests 13 → 11 and 31 → 33, at least one success
operator vanishes identically for every independent local calibration. -/
theorem one_blocked {κ τ U V : Type}
    [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {S : Matrix κ Site ℂ} {F : Matrix τ Site ℂ}
    {T : Matrix U Site ℂ} {G : Matrix V Site ℂ}
    (c : ℝ) (f g : ℤ → ℝ)
    (first : Boundary S F 1 3 (c + f 1 + g 3) (adjusted c f g 1 1))
    (second : Boundary T G 3 1 (c + f 3 + g 1) (adjusted c f g 3 3)) :
    S = 0 ∨ T = 0 :=
  one_blocked_of_joint c f g joint13 joint31 first second

end Workers
