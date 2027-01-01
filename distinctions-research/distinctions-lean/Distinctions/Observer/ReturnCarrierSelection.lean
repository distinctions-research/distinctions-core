module

public import Distinctions.Observer.ReturnCarrierBasis
public import Distinctions.Observer.ReturnCarrierAngles

@[expose] public section

/-!
# A two-offset rigidity theorem for an occupied encounter

Equal ordered deliveries at just two separated placements of one
constant inner pulse force its helper angles and the entire three-qubit
gate. The two entries may initially carry different phases.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real Port

def contact (l h r x y : ℝ) : Gate :=
  pulse A l * pulse (angles h x y) 1 * pulse A r

theorem pulse_injective (G : Gate) (r : ℝ) : Function.Injective (⇑(pulse G r : Gate)) := by
  intro v w e
  have c := congrArg (fun u : State => pulse G (-r) u) e
  dsimp only at c
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, pulse_undo] at c
  exact c

theorem scaled_commute {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {T G : R}
    (e : Commute T G) (z : ℂ) : Commute T (z • G) := e.smul_right z

theorem respects (l h r x y : ℝ) (T : Gate) (s : SymmetricTest T) :
    Commute T (contact l h r x y) := by
  have prep (U : Gate) (t : ℝ) (c : Commute T U) : Commute T (pulse U t) :=
    (c.smul_right _).exp_right ℂ
  exact ((prep _ l s.1).mul_right (prep _ 1
    (((scaled_commute s.1 (h : ℂ)).add_right (scaled_commute s.2.1 (x : ℂ))).add_right (scaled_commute s.2.2 (y : ℂ))))).mul_right
      (prep _ r s.1)

theorem slide (l h r x y d : ℝ) : contact (l+d) h (r-d) x y =
    pulse A d * contact l h r x y * pulse A (-d) := by
  unfold contact
  rw [add_comm l d, sub_eq_add_neg, pulse_add, pulse_add A r]
  simp only [mul_assoc]

theorem select {l h r x y d : ℝ} {z w : ℂ} (i j : Port) (diff : i ≠ j)
    (gap : Real.sin d ≠ 0) (phase : z ≠ 0)
    (read : contact l h r x y i.light = z • j.light)
    (again : contact (l+d) h (r-d) x y i.light = w • j.light) :
    j = i.next ∧ w = z ∧ contact l h r x y = z • A := by
  have inj : Function.Injective (contact l h r x y) :=
    ((pulse_injective A l).comp (pulse_injective (angles h x y) 1)).comp (pulse_injective A r)
  rw [slide, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply] at again
  obtain ⟨choice, common, all⟩ := two_offsets (respects _ _ _ _ _ _ central)
    inj i j diff gap phase read again
  refine ⟨choice, common, propagate (respects _ _ _ _ _) (fun _ s => scaled_commute s.1 z) ?_⟩
  intro k
  rw [all, ← flip_light]
  rfl

theorem rigidity {l h r x y d : ℝ} {z w : ℂ} (i j : Port) (diff : i ≠ j)
    (gap : Real.sin d ≠ 0) (phase : z ≠ 0)
    (outside : 0 ≤ l+r) (inside : 0 ≤ h) (direct : 0 < l+h+r ∧ l+h+r < π/2)
    (leg : 0 ≤ x)
    (read : contact l h r x y i.light = z • j.light)
    (again : contact (l+d) h (r-d) x y i.light = w • j.light) :
    j = i.next ∧ x = y ∧ l+h+r = π/6 ∧ (∃ n : ℕ, x = 2*π/3+n*(2*π)) ∧
    contact l h r x y = I • A := by
  obtain ⟨choice, _, gate⟩ := select i j diff gap phase read again
  obtain ⟨equal,alpha,beta,scalar⟩ := (exact_iff outside inside direct leg phase).mp gate
  exact ⟨choice,equal,alpha,beta,scalar ▸ gate⟩

end Distinctions.Observer.ReturnCarrier
