module

public import Distinctions.Observer.WitnessSplit
public import Distinctions.Observer.WitnessService

@[expose] public section

/-!
# If a residual survives then an entire bit survives

The difference between two projected preparations is fixed. Separating
its positive and negative parts rescales this direction. The new pair can
be perfectly distinguished for all time, even if the original pair could
be distinguished only slightly.
-/
namespace Distinctions.Observer.Witness.Pair
open Matrix Filter Topology
noncomputable section
variable {n X ι κ : Type} [Fintype n] [DecidableEq n] [MetricSpace X] [CompactSpace X]
variable (F : Pair ι κ n) {ρ : X → Mat n} {T : X → X}
variable (E : Experiment ρ T) (work : F.Service ρ T)
include E work

theorem amplify (R : Core.Return T) {x y : X} (agree : F.Agree (ρ x) (ρ y))
    (ne : ρ (R.P x) ≠ ρ (R.P y)) : F.Omission ρ T := by
  let D := ρ (R.P x) - ρ (R.P y)
  have symmetric : D.IsHermitian := (E.valid _).1.1.sub (E.valid _).1.1
  have trace0 : D.trace = 0 := by
    rw [show D = _ - _ from rfl, trace_sub, (E.valid _).2, (E.valid _).2, sub_self]
  obtain ⟨A,B,Z,t,sa,sb,sharp,d,read⟩ :=
    Split.direction symmetric trace0 (sub_ne_zero.mpr ne)
  obtain ⟨u,rfl⟩ := E.full A sa
  obtain ⟨v,rfl⟩ := E.full B sb
  refine ⟨u,v,?_,?_⟩
  · intro Y h
    apply sub_eq_zero.mp
    rw [← trace_sub, ← sub_mul, d, Matrix.smul_mul, trace_smul]
    have e : (D*Y).trace = 0 := by
      unfold D
      rw [sub_mul, trace_sub, F.reading E work R x h, F.reading E work R y h,
        agree Y h, sub_self]
    rw [e,smul_zero]
  · intro m
    obtain ⟨U,_,dual⟩ := F.extract E work R
    have two : (ρ (R.P u)*Z).trace - (ρ (R.P v)*Z).trace = 2 := by
      rw [← dual, ← dual, ← trace_sub, ← sub_mul, d, Matrix.smul_mul, trace_smul]
      rw [d, Matrix.smul_mul, trace_smul] at read
      unfold D at *
      rw [sub_mul, trace_sub, dual, dual, Core.projects E.step R, Core.projects E.step R]
      rwa [sub_mul, trace_sub] at read
    have b := E.binary (R.P u) (R.P v) Z sharp
    exact le_trans (by linarith : 1 ≤ dist (R.P u) (R.P v)) (Core.lower E.step R u v m)

theorem complete (R : Core.Return T) (closed : ¬ F.Omission ρ T) (x y : X) :
    F.Agree (ρ x) (ρ y) ↔ ρ (R.P x) = ρ (R.P y) := by
  constructor
  · exact fun a => Classical.byContradiction fun e => closed (F.amplify E work R a e)
  · intro h Z z
    rw [← F.reading E work R x z, ← F.reading E work R y z, h]

theorem exact_reports (faithful : Function.Injective ρ) (closed : ¬ F.Omission ρ T)
    (x y : X) :
    F.Agree (ρ x) (ρ y) ↔
      Tendsto (fun m => dist (T^[m] x) (T^[m] y)) atTop (𝓝 0) := by
  obtain ⟨R⟩ := Core.exists_return E.step
  rw [F.complete E work R closed, faithful.eq_iff]
  have h := Core.residual E.step R x y
  exact ⟨fun e => by rwa [e,dist_self] at h,
    fun co => dist_eq_zero.mp (tendsto_nhds_unique h co)⟩

end
end Distinctions.Observer.Witness.Pair
