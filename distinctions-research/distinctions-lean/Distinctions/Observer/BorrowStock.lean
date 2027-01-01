module

public import Distinctions.Observer.BorrowPacket

@[expose] public section

/-!
# The five-contact word language

Each half is a binary integer padded to its fixed width. Digits are
listed from low to high. The two conventions exchange the colors.
Ordered stock tests one orientation, common stock tests both, and
closed stock also includes all possible returned orientations.
-/

namespace Distinctions.Observer.Borrow.Stock

abbrev Pair (n : ℕ) := Fin (2^n) × Fin (2^n)

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n+1, x => (x%2 == 1) :: digits n (x/2)

def avoids : List Bool → Bool
  | [] => true
  | true :: true :: _ => false
  | true :: false :: true :: _ => false
  | false :: false :: false :: false :: false :: _ => false
  | _ :: xs => avoids xs

variable {n : ℕ}

def ordered (x : Pair n) : Bool :=
  let w := digits n x.1.val ++ digits n x.2.val
  avoids w || avoids (w.map Bool.not)

def closed (x : Pair n) : Bool := ordered x || ordered x.swap
def common (x : Pair n) : Bool := ordered x && ordered x.swap

def weight (x : Pair n) : ℕ :=
  (digits n x.1.val).count true + (digits n x.2.val).count true

def size (n : ℕ) (f : Pair n → Bool) := Fintype.card {i : Pair n // f i = true}

def words (n : ℕ) := (size n ordered, size n common, size n closed)

theorem one : words 1 = (4,4,4) := by decide
theorem two : words 2 = (12,12,12) := by decide
theorem three : words 3 = (20,10,30) := by decide

set_option maxHeartbeats 1200000 in
theorem four : words 4 = (36,24,48) := by decide

abbrev Sector (n k : ℕ) := {x : Pair n // weight x = k}

def demand (n k : ℕ) := Fintype.card {x : Sector n k // closed x.val = true}

def space (n k : ℕ) := Fintype.card {x : Sector n k // x.val.1 < x.val.2}

def prices (n : ℕ) (k : ℕ) := (demand n k, space n k)

set_option maxHeartbeats 1800000 in
theorem table :
    (List.range 9).map (prices 4) =
      [(0,0),(4,4),(12,12),(8,28),(0,32),(8,28),(12,12),(4,4),(0,0)] := by
  decide

theorem full_marginals :
    ∀ i : Fin (2^3), ∃ j : Fin (2^3), common (n := 3) (i,j) ∧ common (n := 3) (j,i) := by
  decide

theorem length (n x : ℕ) : (digits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [digits,ih]

theorem weight_le (x : Pair n) : weight x ≤ n+n := by
  unfold weight
  apply Nat.add_le_add
  · exact List.count_le_length.trans (le_of_eq (length _ _))
  · exact List.count_le_length.trans (le_of_eq (length _ _))

theorem sufficient (k : ℕ) : demand 4 k ≤ space 4 k := by
  by_cases hk : k < 9
  · have hm : prices 4 k ∈ (List.range 9).map (prices 4) := List.mem_map.mpr
      ⟨k,List.mem_range.mpr hk,rfl⟩
    rw [table] at hm
    have ht : ∀ i ∈ ([(0,0),(4,4),(12,12),(8,28),(0,32),(8,28),(12,12),(4,4),(0,0)]
        : List (ℕ × ℕ)), i.1 ≤ i.2 := by simp
    exact ht _ hm
  · have hu : IsEmpty {x : Sector 4 k // closed x.val = true} :=
      ⟨fun x => by have := weight_le x.val.val; have := x.val.property; omega⟩
    unfold demand
    rw [Fintype.card_eq_zero_iff.mpr hu]
    exact Nat.zero_le _

end Distinctions.Observer.Borrow.Stock
