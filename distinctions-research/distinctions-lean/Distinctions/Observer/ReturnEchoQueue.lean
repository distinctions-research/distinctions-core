module

public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Serve the last echo first

A command becomes eligible for export one round after its last required
read. It vanishes from the queue when its next usable echo arrives.
A missing echo may be dated beyond the chosen horizon.

One ordering works for every future cut. Spend each blank on a command
with latest echo. For any fixed cut, all commands whose echoes come
after it get priority over all others. This gives an exact scalar queue
for each cut, even when many commands arrive together.
-/

namespace Distinctions.Observer.ReturnEcho
open Finset
variable {ι : Type*}

structure Calendar (ι : Type*) where
  jobs : Finset ι
  due : ι → ℕ
  echo : ι → ℕ
  spare : ℕ → ℕ

namespace Calendar
variable (C : Calendar ι)

/-- Among the slots in use, count only those which cannot clear by cut t. -/
def late (s : Finset ι) (t : ℕ) : Finset ι :=
  s.filter fun i => t < C.echo i

/-- Count arrivals after a through b, with echo strictly after t. -/
def work (a b t : ℕ) : ℕ :=
  (C.jobs.filter fun i => a ≤ C.due i ∧ C.due i < b ∧ t < C.echo i).card

theorem no_work (a t : ℕ) : C.work a a t = 0 := by
  unfold work
  rw [filter_eq_empty_iff.mpr (by intro i _; omega), card_empty]

variable [DecidableEq ι]

/-- One actual subset realizes all the truncated counts simultaneously. -/
theorem serve (s : Finset ι) (q : ℕ) :
    ∃ r ⊆ s, ∀ t, (C.late r t).card = (C.late s t).card - q := by
  induction q generalizing s with
  | zero => exact ⟨s, Subset.rfl, fun t => by simp⟩
  | succ q ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmax⟩ := s.exists_max_image C.echo hs
      obtain ⟨r,hr,hcount⟩ := ih (s.erase i)
      refine ⟨r, hr.trans (erase_subset _ _), fun t => ?_⟩
      rw [hcount]
      unfold late
      rw [filter_erase]
      by_cases ht : t < C.echo i
      · rw [card_erase_of_mem (mem_filter.mpr ⟨hi,ht⟩)]
        omega
      · have h : s.filter (fun j => t < C.echo j) = ∅ := by
          refine filter_eq_empty_iff.mpr fun j hj => ?_
          exact fun h => ht (h.trans_le (hmax j hj))
        simp [h]
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅, Subset.rfl, fun t => by simp [late]⟩

/-- Clear echoes before the new waits enter the queue. -/
def incoming (s : Finset ι) (b : ℕ) : Finset ι :=
  C.late (s ∪ C.jobs.filter fun i => C.due i = b) (b+1)

/-- A queued job has already completed its duty and has yet to echo. -/
def Active (s : Finset ι) (b : ℕ) : Prop :=
  ∀ i ∈ s, i ∈ C.jobs ∧ C.due i < b ∧ b < C.echo i

theorem active_next {s r : Finset ι} {b : ℕ} (h : C.Active s b)
    (hr : r ⊆ C.incoming s b) : C.Active r (b+1) := by
  intro i hi
  obtain ⟨hmem,he⟩ := mem_filter.mp (hr hi)
  rcases mem_union.mp hmem with ho|hn
  · obtain ⟨hj,hd,_⟩ := h i ho
    exact ⟨hj,by omega,he⟩
  · obtain ⟨hj,hd⟩ := mem_filter.mp hn
    exact ⟨hj,by omega,he⟩

theorem count_next {s : Finset ι} {b t : ℕ} (h : C.Active s b) (ht : b < t) :
    (C.late (C.incoming s b) t).card =
      (C.late s t).card + C.work b (b+1) t := by
  let n := C.jobs.filter fun i => b ≤ C.due i ∧ C.due i < b+1 ∧ t < C.echo i
  have eq : C.late (C.incoming s b) t = C.late s t ∪ n := by
    ext i
    simp only [late, incoming, n, mem_filter, mem_union]
    constructor
    · rintro ⟨⟨hi|⟨hj,hd⟩,_⟩,he⟩
      · exact Or.inl ⟨hi,he⟩
      · exact Or.inr ⟨hj,by omega,by omega,he⟩
    · rintro (⟨hi,he⟩|⟨hj,h₁,h₂,he⟩)
      · exact ⟨⟨Or.inl hi,by omega⟩,he⟩
      · exact ⟨⟨Or.inr ⟨hj,by omega⟩,by omega⟩,he⟩
  rw [eq, card_union_of_disjoint]
  · rfl
  exact disjoint_left.mpr fun i hi hn =>
    (not_lt.mpr (mem_filter.mp hn).2.1) (h i (mem_filter.mp hi).1).2.1

theorem split_work {a b : ℕ} (hab : a ≤ b) (t : ℕ) :
    C.work a (b+1) t = C.work a b t + C.work b (b+1) t := by
  unfold work
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_union]
    by_cases hi : i ∈ C.jobs
    · simp only [hi,true_and]
      omega
    · simp [hi]
  exact disjoint_left.mpr fun _ h k =>
    (not_lt.mpr (mem_filter.mp k).2.1) (mem_filter.mp h).2.2.1

end Calendar
end Distinctions.Observer.ReturnEcho
