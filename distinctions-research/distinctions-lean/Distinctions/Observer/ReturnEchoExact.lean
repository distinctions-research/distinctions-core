module

public import Distinctions.Observer.ReturnEchoWindow
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Closing the classical encoding bound

A whole packet block can be read as the set of labels exported in it.
This identifies the same two-run model on both sides of the storage
bound. The circuit result additionally implements individual steps by
permutations on blank packet inputs.
-/

namespace Distinctions.Observer.ReturnEcho
open Finset
variable {ι : Type*} [DecidableEq ι] {C : Calendar ι} {m T : ℕ}
  {r : ℕ → Finset ι} {Q : ℕ → ℕ}

def archive (C : Calendar ι) (r : ℕ → Finset ι) (a t : ℕ) :=
  (Ico a t).biUnion (Duties.outgoing C r)

theorem packet_bound (inc : Monotone Q) (leg : C.Legal Q T r) {a t : ℕ}
    (hat : a ≤ t) (ht : t ≤ T) :
    (archive C r a t).card ≤ Q t - Q a := by
  induction t, hat using Nat.le_induction with
  | base => simp [archive]
  | succ t hat ih =>
    have sub : archive C r a (t+1) ⊆ archive C r a t ∪ Duties.outgoing C r t := by
      intro i hi
      obtain ⟨b,hb,h⟩ := mem_biUnion.mp hi
      obtain ⟨lo,up⟩ := mem_Ico.mp hb
      by_cases eq : b = t
      · subst b
        exact mem_union_right _ h
      exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_Ico.mpr ⟨lo,by omega⟩,h⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have spent : (Duties.outgoing C r t).card ≤ Q (t+1) - Q t := leg.spend t ht
    specialize ih (by omega)
    have past := inc hat
    have next : Q t ≤ Q (t+1) := inc (Nat.le_succ _)
    change (archive C r a (t+1)).card ≤ Q (t+1) - Q a
    omega

/-- The reversible trace provides a single encoding of every block. -/
noncomputable def Duties.reader (D : Duties C m T)
    (slots : ∀ t, 0 < t → t ≤ T →
      (C.jobs.filter fun i => D.born i ≤ t ∧ t ≤ C.due i).card + C.spare t = m)
    (inc : Monotone Q) (leg : C.Legal Q T r) (fits : C.Fits r T) : Reader C Q m T where
  born := D.born
  valid i hi := (D.order i hi).2.1
  slots := slots
  state t := encode (D.occupied r t) m
  packets a t := encode (archive C r a t) (Q t - Q a)
  read := by
    intro t i x y hi hb hd ht same
    exact (D.compile leg fits).2.1 t ht i hi hb hd x y same
  undo := by
    intro a b t x y hab hbt ht out mem visible
    apply (encode_eq (D.room leg.initial fits (show b ≤ T by omega)) x y).mpr
    intro i hi
    by_cases seen : i ∈ D.controls (b+1)
    · obtain ⟨hj,hs⟩ := mem_filter.mp seen
      have := D.order i hj
      exact visible i hj (by omega)
    rcases (D.flow leg (by omega : b < T) i seen).mp hi with kept|sent
    · exact (encode_eq (D.room leg.initial fits (show b+1 ≤ T by omega)) x y).mp mem i kept
    · have hw : i ∈ archive C r a t := mem_biUnion.mpr ⟨b,mem_Ico.mpr ⟨hab,hbt⟩,sent⟩
      exact (encode_eq (packet_bound inc leg (show a ≤ t by omega) ht) x y).mp out i hw

theorem exact_reader (D : Duties C m T)
    (slots : ∀ t, 0 < t → t ≤ T →
      (C.jobs.filter fun i => D.born i ≤ t ∧ t ≤ C.due i).card + C.spare t = m)
    (inc : Monotone Q) : Nonempty (Reader C Q m T) ↔ C.Tests Q T := by
  constructor
  · rintro ⟨R⟩
    exact R.tests inc
  exact fun h => ⟨D.reader slots inc (C.legal Q T) (C.sufficient Q h)⟩

/-- The exact minimum packet budget for a single delayed appearance.
The same cumulative supply realizes the reader and the circuit. -/
theorem minimum_packets (T r m D budget : ℕ) (hr : 0 < r) (hm : min T r ≤ m) :
    (∃ Q, Monotone Q ∧ Q 0 = 0 ∧ Q T ≤ budget ∧
      Nonempty (Reader (delayed T r m D) Q m T) ∧
      (duties T r m D hr hm).Circuit Q ((delayed T r m D).run Q)) ↔
      (delayed T r m D).pressure T ≤ budget := by
  constructor
  · rintro ⟨Q,inc,_,cost,⟨R⟩,_⟩
    exact (R.converse inc).trans cost
  intro cost
  let A := delayed T r m D
  let d := duties T r m D hr hm
  refine ⟨A.pressure,A.rising,A.zero,cost,?_,d.optimal⟩
  apply (exact_reader d ?_ A.rising).mpr (A.pressure_passes T)
  intro t _ ht
  have eq : ((range T).filter fun i => i+1 ≤ t ∧ t ≤ i+r) = Ico (t-r) t := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp only [d,duties,delayed,stream,eq,Nat.card_Ico]
  omega

/-- Two one-round duties share one slot. A blank supplied in round one
cannot replace a blank in round two, despite identical total width. -/
theorem too_soon :
    (delayed 2 1 1 0).pressure 2 = 1 ∧
    ¬ Nonempty (Reader (delayed 2 1 1 0) (fun t => min t 1) 1 2) := by
  refine ⟨early 2 1 1 (by decide) (by decide) (by decide),?_⟩
  rintro ⟨R⟩
  have test := R.tests (fun _ _ h => min_le_min h le_rfl) 1 2 (by decide) le_rfl
  exact (by decide : ¬ ((delayed 2 1 1 0).work 1 2 2 + min 1 1 ≤
    (delayed 2 1 1 0).spare 2 + min 2 1)) test

end Distinctions.Observer.ReturnEcho
