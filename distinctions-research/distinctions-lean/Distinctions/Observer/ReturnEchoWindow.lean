module

public import Distinctions.Observer.ReturnEchoCircuit
public import Distinctions.Observer.ReturnEchoDelay

@[expose] public section

/-!
# The exact window of free clearing

With more commands than private slots, zero packet width is possible
exactly when the return comes after the last required read but no later
than the first reuse of that slot in a full circular buffer.
-/

namespace Distinctions.Observer.ReturnEcho

/-- One cut suffices to witness a positive price, though a collection
of cuts may be needed to certify the exact positive amount. -/
theorem Calendar.free {ι : Type*} (C : Calendar ι) (T : ℕ) :
    C.pressure T = 0 ↔ ∀ t, 0 < t → t ≤ T → C.work 0 t t ≤ C.spare t := by
  constructor
  · intro hz t ht hend
    have test := C.pressure_passes T 0 t ht hend
    have := C.rising hend
    omega
  · intro h
    have tests : C.Tests (fun _ => 0) T := by
      intro a t hat ht
      have sub : C.work a t t ≤ C.work 0 t t := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨hj,_,hd,he⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hj,Nat.zero_le _,hd,he⟩
      simpa using sub.trans (h t (by omega) ht)
    exact Nat.eq_zero_of_le_zero (C.minimal (fun _ _ _ => le_rfl) tests)

variable (T r m D : ℕ)

theorem window (hm : r ≤ m) :
    (delayed T r m D).pressure T = 0 ↔ T ≤ m ∨ (r ≤ D ∧ D ≤ m) := by
  unfold delayed
  rw [Calendar.free]
  constructor
  · intro h
    by_cases short : T ≤ m
    · exact Or.inl short
    specialize h T (by omega) le_rfl
    rw [overlap T r m _ le_rfl] at h
    change _ ≤ m - min T r at h
    split at h <;> omega
  · intro fit t _ ht
    rw [overlap T r m _ ht]
    change _ ≤ m - min t r
    split <;> omega

open Finset

/-- The live labels at cut t are precisely the indices in [t−r,t).
In particular, spare capacity is computed before any waiting jobs. -/
def duties (hr : 0 < r) (hm : min T r ≤ m) :
    Duties (delayed T r m D) m T where
  born i := i+1
  order i _ := by simp only [delayed,stream]; omega
  space t ht := by
    have eq : ((range T).filter fun i => i+1 ≤ t ∧ t ≤ i+r) = Ico (t-r) t := by
      ext i
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    simp only [delayed,stream,eq,Nat.card_Ico]
    omega

/-- A matching lower and upper bound. Every exact classical reader
obeying block reversal faces the interval tests. Whenever these pass,
a sequence of controlled permutations can deliver all live answers. -/
theorem realization (hr : 0 < r) (hm : min T r ≤ m) {Q : ℕ → ℕ} (inc : Monotone Q) :
    (Nonempty (Reader (delayed T r m D) Q m T) →
      (delayed T r m D).pressure T ≤ Q T) ∧
    ((delayed T r m D).Tests Q T →
      (duties T r m D hr hm).Circuit Q ((delayed T r m D).run Q)) ∧
    (duties T r m D hr hm).Circuit (delayed T r m D).pressure
      ((delayed T r m D).run (delayed T r m D).pressure) := by
  let d := duties T r m D hr hm
  exact ⟨fun ⟨reader⟩ => reader.converse inc, d.attain, d.optimal⟩

/-- At four live reads and six slots, moving the echo one step later
can remove 194 exports. Another three steps bring back 65 of them. -/
theorem two_hundred :
    (delayed 200 4 6 3).pressure 200 = 194 ∧
    (delayed 200 4 6 4).pressure 200 = 0 ∧
    (delayed 200 4 6 6).pressure 200 = 0 ∧
    (delayed 200 4 6 7).pressure 200 = 65 ∧
    (delayed 200 4 6 8).pressure 200 = 98 := by
  simp only [delayed,exact_cost]
  decide

end Distinctions.Observer.ReturnEcho
