module

public import Distinctions.Observer.WitnessFormation
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# The ledger uses exactly the missing bits

The public parity together with the paired ledger permutes all
2m+1 bit strings. Every ledger word occurs with both final signs.
No injective consensus on this input set can use a smaller alphabet
for everything except that single displayed sign.
-/

namespace Distinctions.Observer.WitnessFormation.Archive

abbrev Shelf (m : ℕ) := List.Vector Pair m
abbrev Config (m : ℕ) := Bool × Shelf m

theorem read_length (P : Bool) (ls : List Pair) : (read P ls).length = ls.length := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨y,z⟩ := a
    simp [read,ih]

variable {m : ℕ}

def save (x : Config m) : Config m :=
  (allxor x.1 x.2.val, ⟨book x.1 x.2.val, (book_length _ _).trans x.2.property⟩)

def load (x : Config m) : Config m :=
  (x.1 ^^ offset x.2.val, ⟨read x.1 x.2.val, (read_length _ _).trans x.2.property⟩)

theorem original (x : Config m) : load (save x) = x := by
  exact Prod.ext (recover_first _ _) (Subtype.ext (recover _ _))

theorem onto : Function.Bijective (save (m := m)) :=
  Finite.injective_iff_bijective.mp (Function.LeftInverse.injective original)

theorem full (x : Config m) : save (load x) = x := by
  obtain ⟨y,rfl⟩ := onto.2 x
  rw [original]

def exactCode (m : ℕ) : Config m ≃ Config m where
  toFun := save
  invFun := load
  left_inv := original
  right_inv := full

/-- Ordered pairs store two bits each. -/
theorem capacity (m : ℕ) : Fintype.card (Shelf m) = 2^(2*m) := by
  rw [card_vector, pow_mul]
  simp [Pair, Fintype.card_prod]

theorem necessary {H : Type} [Fintype H] (operation : Config m → Bool × H)
    (distinct : Function.Injective operation) : 2^(2*m) ≤ Fintype.card H := by
  have h := Fintype.card_le_of_injective operation distinct
  rw [Fintype.card_prod, Fintype.card_prod, capacity, Fintype.card_bool] at h
  omega

def reverseSigns (ls : List Pair) : List Pair :=
  ls.map fun u => (!u.1,!u.2)

theorem parity (x : Bool) (ls : List Pair) :
    allxor (!x) (reverseSigns ls) = !(allxor x ls) := by
  induction ls generalizing x with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨y,z⟩ := a
    have p : (!x ^^ !y ^^ !z) = !(x ^^ y ^^ z) := by cases x <;> cases y <;> cases z <;> rfl
    change allxor (!x ^^ !y ^^ !z) (reverseSigns ls) = !(allxor (x ^^ y ^^ z) ls)
    rw [p,ih]

theorem unchanged (x : Bool) (ls : List Pair) :
    book (!x) (reverseSigns ls) = book x ls := by
  induction ls generalizing x with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨y,z⟩ := a
    have p : (!x ^^ !y ^^ !z) = !(x ^^ y ^^ z) := by cases x <;> cases y <;> cases z <;> rfl
    have cancel (a b : Bool) : (!a ^^ !b) = (a ^^ b) := by cases a <;> cases b <;> rfl
    rw [show reverseSigns ((y,z)::ls) = (!y,!z)::reverseSigns ls from rfl,
      book, book, p, ih, parity, cancel, cancel]

end Distinctions.Observer.WitnessFormation.Archive
