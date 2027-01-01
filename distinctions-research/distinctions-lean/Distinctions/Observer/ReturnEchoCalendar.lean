module

public import Distinctions.Observer.ReturnEchoQueue

@[expose] public section

/-!
# Which dated supplies can serve the calendar?

Q is cumulative. Only Q (b+1) − Q b fresh blanks are available at round
b+1. A trace records the occupied waiting slots, separate from the live
duties already subtracted in the spare capacity. Dropping each command
before its echo consumes one blank.

Every pair of cuts gives a necessary test. For sufficiency, fix a future
cut and follow only jobs that cannot have echoed by then. If this queue
is nonempty, its last empty time certifies its exact size.
-/

namespace Distinctions.Observer.ReturnEcho.Calendar
open Finset
variable {ι : Type*} (C : Calendar ι)

/-- Capacity remaining after live reads, plus the blanks in this block. -/
def Tests (Q : ℕ → ℕ) (T : ℕ) : Prop :=
  ∀ a t, a < t → t ≤ T → C.work a t t + Q a ≤ C.spare t + Q t

theorem count_all {s : Finset ι} {t : ℕ} (h : C.Active s t) :
    C.late s t = s :=
  filter_eq_self.mpr fun i hi => (h i hi).2.2

variable [DecidableEq ι]

structure Legal (Q : ℕ → ℕ) (T : ℕ) (r : ℕ → Finset ι) : Prop where
  initial : r 0 = ∅
  keep : ∀ b < T, r (b+1) ⊆ C.incoming (r b) b
  spend : ∀ b < T, (C.incoming (r b) b \ r (b+1)).card ≤ Q (b+1) - Q b

def Fits (r : ℕ → Finset ι) (T : ℕ) : Prop :=
  ∀ t, 0 < t → t ≤ T → (r t).card ≤ C.spare t

def Feasible (Q : ℕ → ℕ) (T : ℕ) : Prop :=
  ∃ r, C.Legal Q T r ∧ C.Fits r T

variable {C} {Q : ℕ → ℕ} {T : ℕ} {r : ℕ → Finset ι}

theorem Legal.active (h : C.Legal Q T r) {b : ℕ} (hb : b ≤ T) : C.Active (r b) b := by
  induction b with
  | zero => simp [h.initial,Active]
  | succ b ih => exact C.active_next (ih (by omega)) (h.keep b hb)

theorem Legal.block (h : C.Legal Q T r) (inc : Monotone Q)
    {a b t : ℕ} (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T) :
    C.work a b t + Q a ≤ (C.late (r b) t).card + Q b := by
  induction b, hab using Nat.le_induction with
  | base => rw [no_work]; omega
  | succ b hab ih =>
    have hb : b < T := by omega
    have cover : C.late (C.incoming (r b) b) t ⊆
        C.late (r (b+1)) t ∪ (C.incoming (r b) b \ r (b+1)) := by
      intro i hi
      obtain ⟨hin,he⟩ := mem_filter.mp hi
      by_cases hk : i ∈ r (b+1)
      · exact mem_union_left _ (mem_filter.mpr ⟨hk,he⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hin,hk⟩)
    have count := (card_le_card cover).trans (card_union_le _ _)
    rw [C.count_next (h.active hb.le) hbt] at count
    rw [C.split_work hab]
    specialize ih (by omega)
    have budget := h.spend b hb
    have rise : Q b ≤ Q (b+1) := inc (Nat.le_succ b)
    omega

theorem necessary (inc : Monotone Q) (h : C.Feasible Q T) : C.Tests Q T := by
  obtain ⟨r,leg,cap⟩ := h
  intro a t hat ht
  have lower := leg.block inc hat.le (le_refl t) ht
  rw [C.count_all (leg.active ht)] at lower
  have := cap t (by omega) ht
  omega

variable (C Q)

/-- All choices here depend only on dates. No command values are inspected. -/
noncomputable def run : ℕ → Finset ι
  | 0 => ∅
  | b+1 => (C.serve (C.incoming (run b) b) (Q (b+1) - Q b)).choose

theorem step (b : ℕ) :
    C.run Q (b+1) ⊆ C.incoming (C.run Q b) b ∧
    ∀ t, (C.late (C.run Q (b+1)) t).card =
      (C.late (C.incoming (C.run Q b) b) t).card - (Q (b+1) - Q b) := by
  rw [run]
  exact (C.serve _ _).choose_spec

theorem running (b : ℕ) : C.Active (C.run Q b) b := by
  induction b with
  | zero => simp [run,Active]
  | succ b ih => exact C.active_next ih (C.step Q b).1

theorem legal (T : ℕ) : C.Legal Q T (C.run Q) := by
  refine ⟨by rw [run], fun b _ => (C.step Q b).1, ?_⟩
  intro b _
  obtain ⟨hs,hr⟩ := C.step Q b
  have active := C.running Q b
  have hin := C.active_next active (r := C.incoming (C.run Q b) b) Subset.rfl
  specialize hr (b+1)
  rw [C.count_all hin, C.count_all (C.active_next active hs)] at hr
  have := card_sdiff_add_card_eq_card hs
  omega

theorem witness {b t : ℕ} (hb : b ≤ t) :
    ∃ a ≤ b, (C.late (C.run Q b) t).card + Q b ≤ C.work a b t + Q a := by
  induction b with
  | zero => exact ⟨0,le_rfl,by simp [run,late,no_work]⟩
  | succ b ih =>
    rw [(C.step Q b).2 t, C.count_next (C.running Q b) hb]
    obtain ⟨a,ha,prev⟩ := ih (by omega)
    by_cases clear : (C.late (C.run Q b) t).card + C.work b (b+1) t ≤ Q (b+1) - Q b
    · exact ⟨b+1,le_rfl,by omega⟩
    · refine ⟨a, by omega, ?_⟩
      rw [C.split_work ha]
      omega

theorem sufficient (h : C.Tests Q T) : C.Fits (C.run Q) T := by
  intro t ht htT
  obtain ⟨a,ha,bound⟩ := C.witness Q (le_refl t)
  rw [C.count_all (C.running Q t)] at bound
  rcases ha.eq_or_lt with rfl|hlt
  · rw [no_work] at bound
    omega
  · have := h a t hlt htT
    omega

theorem dated (inc : Monotone Q) (T : ℕ) : C.Feasible Q T ↔ C.Tests Q T :=
  ⟨necessary inc, fun h => ⟨_, C.legal Q T, C.sufficient Q h⟩⟩

end Distinctions.Observer.ReturnEcho.Calendar
