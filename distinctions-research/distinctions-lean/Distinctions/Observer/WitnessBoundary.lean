module

public import Distinctions.Observer.WitnessCompact

@[expose] public section

/-!
# Removing one duty

Three of the four individual questions survive. Preparations agreeing
on the report list merge at the very first visit.
-/
namespace Distinctions.Observer.Witness.Example
open Matrix Filter Topology
noncomputable section
section
variable {X : Type} [MetricSpace X] {ρ : X → M} {T : X → X}

theorem constant_reading (E : Experiment ρ T) {Y : M} (s : Sharp Y)
    (h : ∀ x, (ρ (T x)*Y).trace = (ρ x*Y).trace) : survives ρ T Y := by
  have fixed (x : X) (m : ℕ) : (ρ (T^[m] x)*Y).trace = (ρ x*Y).trace := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', h, ih]
  intro x y converge
  have close : Tendsto (fun m => 2 * dist (T^[m] x) (T^[m] y)) atTop (𝓝 0) := by
    simpa using converge.const_mul (2:ℝ)
  have le := ge_of_tendsto close (Eventually.of_forall fun m =>
    (show (ρ x * Y).trace - (ρ y * Y).trace ≤ 2 * dist (T^[m] x) (T^[m] y) by
      simpa only [fixed] using E.binary (T^[m] x) (T^[m] y) Y s))
  have ge := ge_of_tendsto close (Eventually.of_forall fun m =>
    (show (ρ y * Y).trace - (ρ x * Y).trace ≤ 2 * dist (T^[m] x) (T^[m] y) by
      simpa only [fixed, dist_comm (T^[m] y)] using E.binary (T^[m] y) (T^[m] x) Y s))
  exact le_antisymm (sub_nonpos.mp le) (sub_nonpos.mp ge)

theorem three_questions (E : Experiment ρ T) (faithful : Function.Injective ρ)
    (law : ∀ x, ρ (T x) = erase (ρ x)) [CompactSpace X] :
    survives ρ T A ∧ survives ρ T B ∧ survives ρ T C ∧
    ¬ pair.Omission ρ T ∧ ¬ survives ρ T D := by
  have ga := constant_reading E a (fun x => by rw [law]; exact (three_survive _).1)
  have gb := constant_reading E b (fun x => by rw [law]; exact (three_survive _).2.1)
  have lc := constant_reading E c (fun x => by rw [law]; exact (three_survive _).2.2)
  have closed : ¬ pair.Omission ρ T := by
    rintro ⟨x,y,h,apart⟩
    have e : T x = T y := faithful (by rw [law,law,same_after_one (E.valid x) (E.valid y) h])
    have bad := apart 1
    norm_num [e] at bad
  refine ⟨ga,gb,lc,closed,fun ld => ?_⟩
  obtain ⟨k,_,triple,_⟩ := pair.four_questions E (i := false) (a := true)
    (b := false) (j := true) (by decide) (by decide) ga gb lc ld closed
  cases k
  · exact triple.2.1 rfl
  · exact triple.2.2.1 rfl

end

/-- The compact experiment has only two axes per owner and no omission.
Releasing a single duty makes this possible. -/
theorem counterexample :
    survives ρ T A ∧ survives ρ T B ∧ survives ρ T C ∧
    ¬ pair.Omission ρ T ∧ ¬ survives ρ T D :=
  three_questions experiment faithful transition

end
end Distinctions.Observer.Witness.Example
