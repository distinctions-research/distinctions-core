module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two history contacts and an outside job

A slot stores a pair of bits. In a history slot, the first bit selects
a lag and the second records whether the payload is wrong for that lag.
The outside slot is expressed relative to its own two-bit target.
The parameters count *extra* latch settings available on success. Thus
the total numbers of settings on success are n + 1 and k + 1.

The types below enumerate physical choices, including the resting latches.
In private mode the outside job is blocked, so only its rest setting is
available. In pooled mode the two history jobs use the same first slot.
-/

namespace Distinctions.Observer.MemorySwitch

abbrev Letter := Bool × Bool

/-- The number of engaged positions for one requested history letter. -/
def settings (n : ℕ) (a : Bool) (u : Letter) : ℕ :=
  if u = (a,false) then n else 0

abbrev History (n : ℕ) (a : Bool) :=
  Σ u : Letter, Option (Fin (settings n a u))

abbrev Outside (k : ℕ) := History k false

/-- The extra job never gets a usable slot here. -/
abbrev Separate (n : ℕ) (a b : Bool) := History n a × History n b

/-- Pooled but closed. Both rest, or precisely one history latch engages. -/
abbrev Loose (n : ℕ) (a b : Bool) :=
  Σ u : Letter, Option (Fin (settings n a u) ⊕ Fin (settings n b u))

/-- Pooled with both history latches engaged. -/
abbrev Bond (n : ℕ) (a b : Bool) :=
  Σ u : Letter, Fin (settings n a u) × Fin (settings n b u)

abbrev Closed (n k : ℕ) (a b : Bool) :=
  Separate n a b ⊕ (Loose n a b × Outside k)

abbrev Engaged (n k : ℕ) (a b : Bool) := Bond n a b × Outside k

abbrev Contact (n k : ℕ) (a b : Bool) := Closed n k a b ⊕ Engaged n k a b

def base (n k : ℕ) := (n+4)^2 + (k+4)*(2*n+4)
def gain (n k : ℕ) := (k+4)*n^2

open Fintype

theorem history_count (n : ℕ) (a : Bool) : card (History n a) = n+4 := by
  cases a <;> simp [History,Letter,card_sigma,sum_prod_type,sum_bool,settings] <;> ring

theorem loose_count (n : ℕ) (a b : Bool) : card (Loose n a b) = 2*n+4 := by
  cases a <;> cases b <;>
    simp [Loose,Letter,card_sigma,sum_prod_type,sum_bool,settings] <;> ring

theorem bond_count (n : ℕ) (a b : Bool) :
    card (Bond n a b) = if a = b then n^2 else 0 := by
  cases a <;> cases b <;>
    simp [Bond,Letter,card_sigma,sum_prod_type,sum_bool,settings,pow_two]

theorem closed_count (n k : ℕ) (a b : Bool) : card (Closed n k a b) = base n k := by
  rw [card_sum,card_prod,card_prod,history_count,history_count,loose_count,history_count]
  unfold base
  ring

theorem engaged_count (n k : ℕ) (a b : Bool) :
    card (Engaged n k a b) = if a = b then gain n k else 0 := by
  rw [card_prod,bond_count,history_count]
  split <;> simp [gain,mul_comm]

/-- The entire preference for agreeing lags consists of usable double contacts. -/
theorem contact_count (n k : ℕ) (a b : Bool) :
    card (Contact n k a b) = base n k + if a = b then gain n k else 0 := by
  rw [card_sum,closed_count,engaged_count]

theorem excess (n k : ℕ) (a : Bool) :
    card (Contact n k a a) = card (Contact n k a (!a)) + card (Engaged n k a a) := by
  rw [contact_count,contact_count,engaged_count]
  cases a <;> simp

/-- A comparison against the squared critical ratio for seven extra history
settings. The infinite square-lattice transition is an external input. -/
theorem threshold :
    gain 7 3 ^ 2 < 2*(base 7 3)^2 ∧ 2*(base 7 4)^2 < gain 7 4 ^ 2 := by
  decide

end Distinctions.Observer.MemorySwitch
