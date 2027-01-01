module

public import Distinctions.Observer.WitnessDual
public import Distinctions.Observer.WitnessOrientation

@[expose] public section

/-!
# From surviving questions to the dimension test

The forward step acts on a compact operational state space. A readout can
be asked one visit later. Every density matrix can be prepared. Distances
are measured in units in which a certain binary distinction costs one.
-/
namespace Distinctions.Observer.Witness
open Matrix Filter Topology
noncomputable section
variable {n X ι κ : Type} [Fintype n] [DecidableEq n] [MetricSpace X]

structure Experiment (ρ : X → Mat n) (T : X → X) : Prop where
  valid : ∀ x, State (ρ x)
  full : Dual.Full ρ
  step : LipschitzWith 1 T
  linear : Dual.Pulls ρ T
  continuous : ∀ A : Mat n, Continuous fun x => (ρ x * A).trace
  binary : ∀ x y A, Sharp A →
    (ρ x * A).trace - (ρ y * A).trace ≤ 2 * dist x y

def survives (ρ : X → Mat n) (T : X → X) (A : Mat n) : Prop :=
  ∀ x y, Tendsto (fun m => dist (T^[m] x) (T^[m] y)) atTop (𝓝 0) →
    (ρ x * A).trace = (ρ y * A).trace

namespace Pair
variable (F : Pair ι κ n) {ρ : X → Mat n} {T : X → X}

def Service (ρ : X → Mat n) (T : X → X) : Prop :=
  (∀ i, survives ρ T (F.G i)) ∧ (∀ j, survives ρ T (F.L j))

def Omission (ρ : X → Mat n) (T : X → X) : Prop :=
  ∃ x y, F.Agree (ρ x) (ρ y) ∧ ∀ m : ℕ, 1 ≤ dist (T^[m] x) (T^[m] y)

variable [CompactSpace X] (E : Experiment ρ T) (work : F.Service ρ T)
include E

theorem keeps_one (R : Core.Return T) (U : Channel n)
    (s : ∀ A, (U.Q A).IsHermitian)
    (u : ∀ A x, (ρ x * U.Q A).trace = (ρ (R.P x) * A).trace)
    (A : Mat n) (a : Sharp A) (kept : survives ρ T A) : U.Q A = A := by
  apply Dual.separates ρ E.full (s _) a.sym
  intro x
  rw [u, kept x (R.P x) (Core.coalesce E.step R x)]

omit [CompactSpace X] in
theorem permanent_bit (R : Core.Return T) (U : Channel n)
    (u : ∀ A x, (ρ x * U.Q A).trace = (ρ (R.P x) * A).trace)
    (bit : F.Hidden U) : F.Omission ρ T := by
  obtain ⟨A,B,Z,hA,hB,agree,s,fixed,yes,no⟩ := bit
  obtain ⟨x,rfl⟩ := E.full A hA
  obtain ⟨y,rfl⟩ := E.full B hB
  refine ⟨x,y,agree,fun m => ?_⟩
  have h := E.binary (R.P x) (R.P y) Z s
  rw [← u, ← u, fixed, yes, no] at h
  exact le_trans (by linarith : 1 ≤ dist (R.P x) (R.P y)) (Core.lower E.step R x y m)

include work

theorem extract (R : Core.Return T) :
    ∃ U : Channel n, F.Keeps U ∧ ∀ A x, (ρ x * U.Q A).trace = (ρ (R.P x) * A).trace := by
  obtain ⟨U,s,u⟩ := Dual.adjoint ρ E.full E.valid (Dual.recurrent ρ R E.continuous E.linear)
  have fix := keeps_one E R U s u
  exact ⟨U,⟨fun i => fix _ (F.g i) (work.1 i), fun j => fix _ (F.l j) (work.2 j)⟩,u⟩

theorem reading (R : Core.Return T) (x : X) {A : Mat n} (a : F.model.Span A) :
    (ρ (R.P x) * A).trace = (ρ x * A).trace := by
  obtain ⟨U,k,u⟩ := F.extract E work R
  rw [← u, F.listed k a]

/-- No time generator, interaction term or imposed number of axes.
The sign on the right compares the two volume operators. -/
theorem selection [Nonempty n] {i a : ι} {b j : κ} (p : i ≠ a) (q : b ≠ j) :
    F.Omission ρ T ∨ ∃ i a c b j d, Third i a c ∧ Third b j d ∧
      (F.volume i a c b j d = 1 ∨ F.volume i a c b j d = -1) := by
  obtain ⟨R⟩ := Core.exists_return E.step
  obtain ⟨U,k,u⟩ := F.extract E work R
  rcases F.dichotomy k p q with bit|orientation
  · exact Or.inl (F.permanent_bit E R U u bit)
  · exact Or.inr orientation

end Pair
end
end Distinctions.Observer.Witness
