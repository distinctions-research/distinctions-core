module

public import Distinctions.Observer.ProbeCount
public import Distinctions.Observer.ProbeBudget

@[expose] public section

/-!
# A detection spends a distinct switch

The previous probe read the slot r. The next one reads t+i, so a
different answer requires a switch on an edge with left endpoint
from r through t+i−1. All earlier detections were already charged
to edges strictly before r. A path numbered from one can set its
unused zeroth value equal to its first value.
-/

namespace Distinctions.Observer.ProbeScale

open Finset

def changes (b : ℕ → Bool) (n : ℕ) : ℕ :=
  ((range n).filter fun i => b i ≠ b (i+1)).card

def slots (b : ℕ → Bool) (r t j : ℕ) : Finset (Fin (width t j)) :=
  univ.filter fun i => b r ≠ b (t+i.val)

def mark {L : ℕ} (s : Finset (Fin L)) (i : Fin L) : ℕ :=
  if i ∈ s then 1 else 0

theorem changes_mono (b : ℕ → Bool) {r t : ℕ} (h : r ≤ t) :
    changes b r ≤ changes b t :=
  card_le_card (filter_subset_filter _ (range_mono h))

theorem changes_strict (b : ℕ → Bool) {r t : ℕ} (h : r ≤ t) (hb : b r ≠ b t) :
    changes b r < changes b t := by
  induction t, h using Nat.le_induction with
  | base => exact False.elim (hb rfl)
  | succ n hn ih =>
    by_cases hs : b n = b (n+1)
    · exact (ih (by rwa [hs])).trans_le (changes_mono b (Nat.le_succ n))
    have he : changes b (n+1) = changes b n + 1 := by
      simp [changes,range_add_one,filter_insert,hs]
    rw [he]
    exact Nat.lt_succ_of_le (changes_mono b hn)

theorem update (b : ℕ → Bool) {r t j : ℕ} (hr : r < t)
    (hj : j ≤ changes b r) (i : Fin (width t j)) :
    j + mark (slots b r t j) i ≤ changes b (t+i.val) := by
  have h := hr.le.trans (Nat.le_add_right t i.val)
  unfold mark
  split
  · rename_i hi
    exact Nat.succ_le_of_lt (hj.trans_lt (changes_strict b h (mem_filter.mp hi).2))
  · exact hj.trans (changes_mono b h)

theorem marked {L : ℕ} (s : Finset (Fin L)) : ∑ i, mark s i = s.card := by
  simp [mark,← sum_filter]

end Distinctions.Observer.ProbeScale
