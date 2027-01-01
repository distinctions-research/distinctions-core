module

public import LocalWitness

@[expose] public section

namespace Vacancy

/-- The reachable tables form precisely one cycle of length n(n − 1).
Index zero starts vacant, every claimant starts in its own seat, and
opposite slides increment and decrement the same coordinate. -/
theorem slide_cycle (n : Int) (hn : 3 ≤ n) :
    (∀ i, Slot n i → state n 0 i = i) ∧
    (∀ k, matching n (state n k)) ∧
    (∀ k, step n 1 (state n k) = state n (k+1)) ∧
    (∀ k, step n (-1) (state n k) = state n (k-1)) ∧
    (∀ k l, state n k = state n l ↔ k % (n*(n-1)) = l % (n*(n-1))) ∧
    (∀ f, Reach n f ↔ ∃ k, f = state n k) := by
  refine ⟨fun i => start n i hn, fun k => is_matching n k hn,
    fun k => forward n k hn, fun k => backward n k hn,
    fun k l => orbit n k l hn, fun f => ⟨only_dates n hn f, ?_⟩⟩
  rintro ⟨k, rfl⟩
  exact all_dates n k hn

end Vacancy

namespace Receiver
open Vacancy

variable {n : Int}

/-- The certificate stated directly for two reachable tables. The observers
do not need the signed displacements, elapsed time, or directions of motion. -/
theorem reachable_sound (hn : 4 ≤ n) (p : 4 ∣ n) (f g : Board)
    (hf : Reach n f) (hg : Reach n g)
    (before : seen 1 (f 1) = seen (n-1) (f (n-1)))
    (after : seen 1 (g 1) = seen (n-1) (g (n-1)))
    (flip : seen 1 (f 1) ≠ seen 1 (g 1)) :
    ∀ i, 0 < i → i < n → f i ≠ g i := by
  obtain ⟨k, rfl⟩ := only_dates n (by omega) f hf
  obtain ⟨l, rfl⟩ := only_dates n (by omega) g hg
  exact sound (k := k) (l := l) (by omega) p ⟨before, after, flip⟩

end Receiver
