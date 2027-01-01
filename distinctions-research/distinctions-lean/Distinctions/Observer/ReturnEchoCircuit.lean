module

public import Distinctions.Observer.ReturnEchoGate

@[expose] public section

/-!
# Compiling a queue trace

At a given round only births and the first echoes after duty control
the gate. Registers have the same encoding at both ends of a transition.
This gives a circuit starting blank, with no dependence on unobserved
commands. The permutations are existence results for a fixed schedule.
No bound on gate depth or mechanism generating the schedule is assumed.
-/

namespace Distinctions.Observer.ReturnEcho
open Finset
variable {ι : Type*} {C : Calendar ι} {Q : ℕ → ℕ} {m T : ℕ}

structure Duties (C : Calendar ι) (m T : ℕ) where
  born : ι → ℕ
  order : ∀ i ∈ C.jobs, 0 < born i ∧ born i ≤ C.due i ∧ C.due i < C.echo i
  space : ∀ t ≤ T,
    (C.jobs.filter fun i => born i ≤ t ∧ t ≤ C.due i).card + C.spare t ≤ m

namespace Duties
variable [DecidableEq ι] (D : Duties C m T)

def occupied (r : ℕ → Finset ι) (t : ℕ) :=
  (C.jobs.filter fun i => D.born i ≤ t ∧ t ≤ C.due i) ∪ r t

def controls (t : ℕ) := C.jobs.filter fun i => D.born i = t ∨ C.echo i = t

def outgoing (C : Calendar ι) (r : ℕ → Finset ι) (b : ℕ) :=
  C.incoming (r b) b \ r (b+1)

variable {r : ℕ → Finset ι}

theorem empty (h : r 0 = ∅) : D.occupied r 0 = ∅ := by
  unfold occupied
  rw [h,union_empty]
  exact filter_eq_empty_iff.mpr fun i hi hv => not_le.mpr (D.order i hi).1 hv.1

theorem room (h : r 0 = ∅) (fits : C.Fits r T) {t : ℕ} (ht : t ≤ T) :
    (D.occupied r t).card ≤ m := by
  by_cases hz : t = 0
  · rw [hz,D.empty h,card_empty]
    exact Nat.zero_le _
  exact (card_union_le _ _).trans
    ((Nat.add_le_add_left (fits t (by omega) ht) _).trans (D.space t ht))

/-- Unobserved labels cross the round in one of two places. -/
theorem flow (leg : C.Legal Q T r) {b : ℕ} (hb : b < T) (i : ι) (hi : i ∉ D.controls (b+1)) :
    i ∈ D.occupied r b ↔ i ∈ D.occupied r (b+1) ∨ i ∈ outgoing C r b := by
  have split : i ∈ D.occupied r (b+1) ∨ i ∈ outgoing C r b ↔
      (i ∈ C.jobs ∧ D.born i ≤ b+1 ∧ b+1 ≤ C.due i) ∨ i ∈ C.incoming (r b) b := by
    simp only [occupied,outgoing,mem_union,mem_filter,mem_sdiff]
    have := @leg.keep b hb i
    tauto
  rw [split]
  simp only [occupied,Calendar.incoming,Calendar.late,controls,mem_union,mem_filter] at hi ⊢
  by_cases hr : i ∈ r b
  · obtain ⟨hj,hd,he⟩ := leg.active hb.le i hr
    simp only [hr,hj,true_and,or_true,true_or,true_iff] at hi ⊢
    omega
  by_cases hj : i ∈ C.jobs
  · have ord := D.order i hj
    simp only [hr,hj,true_and,or_false,false_or] at hi ⊢
    omega
  simp [hr,hj]

/-- Each round reads its permitted controls and acts by a permutation
of the private memory and exactly the packet available in that round. -/
def Circuit (Q : ℕ → ℕ) (r : ℕ → Finset ι) : Prop :=
  (∀ x : ι → Bool, encode (D.occupied r 0) m x = (fun _ => false)) ∧
  (∀ t ≤ T, ∀ i ∈ C.jobs, D.born i ≤ t → t ≤ C.due i → ∀ x y,
    encode (D.occupied r t) m x = encode (D.occupied r t) m y → x i = y i) ∧
  ∀ b < T, ∀ v : ↥(D.controls (b+1)) → Bool,
    ∃ p : Equiv.Perm (Bits m × Bits (Q (b+1) - Q b)), ∀ x : ι → Bool,
      (∀ i : ↥(D.controls (b+1)), x i = v i) →
      p (encode (D.occupied r b) m x, fun _ => false) =
        (encode (D.occupied r (b+1)) m x, encode (outgoing C r b) (Q (b+1) - Q b) x)

theorem compile (leg : C.Legal Q T r) (fits : C.Fits r T) : D.Circuit Q r := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simp [D.empty leg.initial,encode]
  · intro t ht i hi birth due x y same
    exact (encode_eq (D.room leg.initial fits ht) x y).mp same i
      (mem_union_left _ (mem_filter.mpr ⟨hi,birth,due⟩))
  · intro b hb v
    exact gate (D.room leg.initial fits hb.le) (D.room leg.initial fits hb)
      (leg.spend b hb) (D.flow leg hb) v

theorem attain (h : C.Tests Q T) : D.Circuit Q (C.run Q) :=
  D.compile (C.legal Q T) (C.sufficient Q h)

theorem optimal : D.Circuit C.pressure (C.run C.pressure) :=
  D.attain (C.pressure_passes T)

end Duties
end Distinctions.Observer.ReturnEcho
