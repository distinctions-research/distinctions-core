module

public import Distinctions.Observer.BorrowSupport
public import Distinctions.Observer.BorrowStock

@[expose] public section

/-!
# The first feasible packet widths

Allowing only inputs legal in either order gives width three.
If every legal launch and every returned order must be accepted,
width three is impossible even with arbitrary coherent codes.
Width four can use a separate pair of writes and receivers in each
weight sector. The sector capacities count actual exchanged pairs.
-/

namespace Distinctions.Observer.Borrow.Stock

variable {n k : ℕ}

theorem back : Function.Involutive (Prod.swap : Pair n → Pair n) := fun _ => rfl

theorem orientation : Representatives (Prod.swap : Pair n → Pair n) (fun x => x.1 < x.2) := by
  constructor
  · exact fun _ h => lt_asymm h
  · rintro ⟨i,j⟩
    rcases lt_trichotomy i j with h|rfl|h
    · exact Or.inl h
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl h)

theorem stable (x : Pair n) (h : closed x = true) : closed x.swap = true := by
  unfold closed at *
  rw [Prod.swap_swap,Bool.or_comm]
  exact h

theorem shared (x : Pair n) (h : common x = true) : common x.swap = true := by
  unfold common at *
  rw [Prod.swap_swap,Bool.and_comm]
  exact h

def AllOrders (n : ℕ) : Prop :=
  Works Prod.swap back (fun x : Pair n => closed x = true) stable

def BothLegal (n : ℕ) : Prop :=
  Works Prod.swap back (fun x : Pair n => common x = true) shared

def available (n : ℕ) := Fintype.card {x : Pair n // x.1 < x.2}

theorem all_iff : AllOrders n ↔ size n closed ≤ available n := works_iff back stable orientation

theorem both_iff : BothLegal n ↔ size n common ≤ available n := works_iff back shared orientation

set_option maxRecDepth 4000 in
theorem room : (available 1,available 2,available 3,available 4) = (1,6,28,120) := by decide

/-- The ordinary two-copy count succeeds at width three. The
exchange test rules out every reversible launch and receipt. -/
theorem obstruction :
    2 * size 3 closed ≤ Fintype.card (Pair 3) ∧
    size 3 closed = 30 ∧ available 3 = 28 ∧ ¬ AllOrders 3 := by
  rw [all_iff]
  have h : size 3 closed = 30 := congrArg (fun x => x.2.2) three
  have j : available 3 = 28 := congrArg (fun x => x.2.2.1) room
  rw [h,j]
  decide

theorem minimum :
    IsLeast {n | 0 < n ∧ BothLegal n} 3 ∧ IsLeast {n | 0 < n ∧ AllOrders n} 4 := by
  have sizes := And.intro one (And.intro two (And.intro three four))
  simp only [words,Prod.mk.injEq] at sizes
  have capacities := room
  simp only [Prod.mk.injEq] at capacities
  constructor
  · constructor
    · exact ⟨by decide,both_iff.mpr (by omega)⟩
    · rintro n ⟨hn,h⟩
      have hc := both_iff.mp h
      by_contra hr
      interval_cases n <;> omega
  · constructor
    · exact ⟨by decide,all_iff.mpr (by omega)⟩
    · rintro n ⟨hn,h⟩
      have hc := all_iff.mp h
      by_contra hr
      interval_cases n <;> omega

def flip (x : Sector n k) : Sector n k :=
  ⟨x.val.swap,(show weight x.val.swap = weight x.val from Nat.add_comm _ _).trans x.property⟩

theorem returns : Function.Involutive (flip (n := n) (k := k)) := fun _ => rfl

theorem within : Representatives (flip (n := n) (k := k)) (fun x => x.val.1 < x.val.2) := by
  constructor
  · exact fun _ h => lt_asymm h
  · rintro ⟨⟨i,j⟩,hw⟩
    rcases lt_trichotomy i j with h|rfl|h
    · exact Or.inl h
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl h)

def Conserved (n k : ℕ) : Prop :=
  Works flip returns (fun x : Sector n k => closed x.val = true) (fun x h => stable x.val h)

theorem conserved_iff : Conserved n k ↔ demand n k ≤ space n k :=
  works_iff returns (fun x h => stable x.val h) within

theorem weight_four (k : ℕ) : Conserved 4 k := conserved_iff.mpr (sufficient k)

end Distinctions.Observer.Borrow.Stock
