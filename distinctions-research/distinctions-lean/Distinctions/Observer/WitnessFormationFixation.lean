module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-!
# Agreement without a last sign

Translate a prescribed path by each integer offset. It suffices that
the chance of a wall between consecutive translates vanishes along one
cofinal collection of dates. Ergodicity is used only for the spatial
event that some translate settles, a condition distinct from reflection
between opposite dates.
-/

namespace Distinctions.Observer.WitnessFormation.Fixation
open Set MeasureTheory Filter Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure Readings (Ω : Type) [MeasurableSpace Ω] where
  atSite : Ω → ℕ → ℤ → Bool
  visible : ∀ t i b, MeasurableSet {w | atSite w t i = b}

variable (R : Readings Ω)

def gap (i j : ℤ) (t : ℕ) : Set Ω := {w | R.atSite w t i ≠ R.atSite w t j}

def fixed (i : ℤ) (b : Bool) (n : ℕ) : Set Ω :=
  {w | ∀ t ≥ n, R.atSite w t i = b}

def settles (b : Bool) : Set Ω := ⋃ i : ℤ, ⋃ n : ℕ, fixed R i b n

theorem measured (b : Bool) : MeasurableSet (settles R b) := by
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro n
  have e : fixed R i b n = ⋂ t : ℕ, ⋂ _ : n ≤ t, {w | R.atSite w t i = b} := by
    ext w
    simp [fixed]
  rw [e]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => R.visible t i b

theorem invariant {shift : Ω → Ω}
    (move : ∀ w t i, R.atSite (shift w) t i = R.atSite w t (i+1)) (b : Bool) :
    shift ⁻¹' settles R b = settles R b := by
  ext w
  simp only [mem_preimage, settles, mem_iUnion, fixed, mem_setOf_eq, move]
  constructor
  · rintro ⟨i,n,h⟩
    exact ⟨i+1,n,h⟩
  · rintro ⟨i,n,h⟩
    exact ⟨i-1,n,by simpa using h⟩

theorem exchange {flip : Ω → Ω}
    (mirror : ∀ w t i, R.atSite (flip w) t i = !(R.atSite w t i)) (b : Bool) :
    flip ⁻¹' settles R b = settles R (!b) := by
  ext w
  simp only [mem_preimage, settles, mem_iUnion, fixed, mem_setOf_eq, mirror, Bool.not_eq_eq_eq_not]

variable {l : Filter ℕ} [l.NeBot] (late : l ≤ atTop)
    (vanish : ∀ i : ℤ, Tendsto (fun t => μ (gap R i (i+1) t)) l (𝓝 0))
include vanish

theorem walk (i : ℤ) (k : ℕ) :
    Tendsto (fun t => μ (gap R i (i+k) t)) l (𝓝 0) := by
  induction k with
  | zero => simp [gap]
  | succ k ih =>
    have d := ih.add (vanish (i+k))
    rw [zero_add] at d
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d
      (fun _ => zero_le _) (fun t => ?_)
    apply le_trans _ (measure_union_le _ _)
    apply measure_mono
    intro w h
    change R.atSite w t i ≠ R.atSite w t (i+↑(k+1)) at h
    rw [Nat.cast_succ, ← add_assoc] at h
    by_cases e : R.atSite w t i = R.atSite w t (i+k)
    · exact Or.inr (fun r => h (e.trans r))
    · exact Or.inl e

theorem together (i j : ℤ) : Tendsto (fun t => μ (gap R i j t)) l (𝓝 0) := by
  by_cases e : i ≤ j
  · simpa only [show i+((j-i).toNat : ℤ) = j by omega] using walk R vanish i (j-i).toNat
  have symm (t : ℕ) : gap R i j t = gap R j i t := by ext w; exact ne_comm
  simpa only [symm, show j+((i-j).toNat : ℤ) = i by omega] using walk R vanish j (i-j).toNat

include late

theorem incompatible (i j : ℤ) (b : Bool) (n m : ℕ) :
    μ (fixed R i b n ∩ fixed R j (!b) m) = 0 := by
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto (together R vanish i j)
  refine (eventually_ge_atTop (max n m)).filter_mono late |>.mono ?_
  intro t ht
  apply measure_mono
  intro w hw
  change R.atSite w t i ≠ R.atSite w t j
  rw [hw.1 t (le_trans (le_max_left _ _) ht), hw.2 t (le_trans (le_max_right _ _) ht)]
  cases b <;> decide

theorem exclusion (b : Bool) : μ (settles R b ∩ settles R (!b)) = 0 := by
  unfold settles
  simp only [iUnion_inter, inter_iUnion]
  exact measure_iUnion_null fun i => measure_iUnion_null fun n =>
    measure_iUnion_null fun j => measure_iUnion_null fun m => incompatible R late vanish j i b m n

/-- The layout version needs sign exchange to fix invariant events
modulo null sets. Spatial ergodicity implies it as a special case. -/
theorem relative {shift flip : Ω → Ω}
    (move : ∀ w t i, R.atSite (shift w) t i = R.atSite w t (i+1))
    (mirror : ∀ w t i, R.atSite (flip w) t i = !(R.atSite w t i))
    (preserve : ∀ E : Set Ω, MeasurableSet E → shift ⁻¹' E = E → μ (E \ (flip ⁻¹' E)) = 0)
    (b : Bool) : μ (settles R b) = 0 := by
  have p := preserve _ (measured R b) (invariant R move b)
  rw [exchange R mirror b] at p
  rw [← measure_inter_add_diff (settles R b) (measured R (!b)), p, exclusion R late vanish b,
    zero_add]

/-- A measurable, translation-invariant event has probability zero or
has null complement. The reversing map exchanges readings at the same date. -/
theorem no_settling {shift flip : Ω → Ω}
    (move : ∀ w t i, R.atSite (shift w) t i = R.atSite w t (i+1))
    (mirror : ∀ w t i, R.atSite (flip w) t i = !(R.atSite w t i))
    (law : MeasurePreserving flip μ μ)
    (ergodic : ∀ E : Set Ω, MeasurableSet E → shift ⁻¹' E = E → μ E = 0 ∨ μ Eᶜ = 0) :
    ∀ᵐ w ∂μ, ∀ (i : ℤ) (b : Bool) (n : ℕ), ∃ t ≥ n, R.atSite w t i = b := by
  have z (b : Bool) : μ (settles R b) = 0 := by
    refine relative R late vanish move mirror ?_ b
    intro E h inv
    rcases ergodic E h inv with a|a
    · exact measure_mono_null diff_subset a
    · exact measure_mono_null (fun _ hx => hx.2) (law.preimage_null a)
  apply ae_iff.mpr
  refine measure_mono_null ?_ (measure_union_null (z false) (z true))
  intro w h
  by_contra impossible
  apply h
  intro i b n
  by_contra miss
  have a : w ∈ settles R (!b) := by
    apply mem_iUnion.mpr
    refine ⟨i, mem_iUnion.mpr ⟨n, ?_⟩⟩
    intro t ht
    have neq : R.atSite w t i ≠ b := fun e => miss ⟨t,ht,e⟩
    cases b <;> cases h' : R.atSite w t i <;> simp_all
  cases b
  · exact impossible (Or.inr a)
  · exact impossible (Or.inl a)

omit vanish in
/-- Every one of a countable list of predetermined observers changes
readings infinitely often. The paths may move arbitrarily fast. -/
theorem observers {ι : Type} [Countable ι] (route : ι → ℕ → ℤ)
    {shift flip : Ω → Ω}
    (move : ∀ w t i, R.atSite (shift w) t i = R.atSite w t (i+1))
    (mirror : ∀ w t i, R.atSite (flip w) t i = !(R.atSite w t i))
    (law : MeasurePreserving flip μ μ)
    (ergodic : ∀ E : Set Ω, MeasurableSet E → shift ⁻¹' E = E → μ E = 0 ∨ μ Eᶜ = 0)
    (walls : ∀ a i, Tendsto (fun t => μ (gap R (route a t+i) (route a t+i+1) t)) l (𝓝 0)) :
    ∀ᵐ w ∂μ, ∀ (a : ι) (n : ℕ), ∃ t ≥ n,
      R.atSite w t (route a t) ≠ R.atSite w (t+1) (route a (t+1)) := by
  apply ae_all_iff.mpr
  intro a
  let P : Readings Ω := ⟨fun w t i => R.atSite w t (route a t+i),
    fun _ _ _ => R.visible _ _ _⟩
  have h : ∀ i, Tendsto (fun t => μ (gap P i (i+1) t)) l (𝓝 0) := by
    intro i
    simpa only [P, gap, add_assoc] using walls a i
  have step : ∀ w t i, P.atSite (shift w) t i = P.atSite w t (i+1) := by
    intro w t i
    simp only [P, move, add_assoc]
  have mirrorP : ∀ w t i, P.atSite (flip w) t i = !(P.atSite w t i) :=
    fun w t i => mirror w t _
  refine (no_settling P late h step mirrorP law ergodic).mono ?_
  intro w hw n
  let s (t : ℕ) := R.atSite w t (route a t)
  obtain ⟨t,ht,e⟩ := hw 0 (!(s n)) n
  have different : s t = !(s n) := by simpa only [P, add_zero, s] using e
  by_contra never
  have same : s n = s t := by
    clear different e
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans (by
        by_contra p
        exact never ⟨j,h,p⟩)
  exact (Bool.not_eq_self _).mp (different.symm.trans same.symm)

end Distinctions.Observer.WitnessFormation.Fixation
