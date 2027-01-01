module

public import Std

@[expose] public section

/-!
# Success by deadline under packed ranks

The packed-rank invariant is a hypothesis of this model. -/
namespace Distinctions.Observer.ReturnMiss

def deliver (hits rank : Nat) : Option Nat :=
  if rank < hits then none else some (rank - hits)

def remaining (rank : Nat) : List Nat → Option Nat
  | [] => some rank
  | k :: ks => (deliver k rank).bind (fun r => remaining r ks)

theorem exact_rank (xs : List Nat) (r : Nat) :
    remaining r xs = if r < xs.sum then none else some (r - xs.sum) := by
  induction xs generalizing r with
  | nil => simp [remaining]
  | cons a xs ih =>
    simp only [remaining, deliver, List.sum_cons]
    split
    · rw [if_pos (by omega : r < a + xs.sum)]
      rfl
    · simp only [Option.bind, ih]
      split <;> split <;> first | rfl | omega | congr 1 <;> omega

theorem leaves_exactly (xs : List Nat) (r m : Nat) (h : r < m) :
    remaining r xs = none ↔ r < min m xs.sum := by
  rw [exact_rank]
  split
  · simp; omega
  · simp; omega

theorem unique_past {α : Type} (left right future : α → Prop)
    (a : ∀ i, left i ↔ ¬future i) (b : ∀ i, right i ↔ ¬future i) :
    ∀ i, left i ↔ right i := fun i => (a i).trans (b i).symm

theorem old_path (a b c d e : Bool) :
    (((a ^^ b) ^^ (b ^^ c)) ^^ ((c ^^ d) ^^ (d ^^ e))) = (a ^^ e) := by
  decide +revert
def waitCount (m : Nat) : List Nat → Nat
  | [] => m
  | k :: ks => waitCount (m-k) ks

theorem rest (xs : List Nat) (m : Nat) : waitCount m xs = m - xs.sum := by
  induction xs generalizing m with
  | nil => simp [waitCount]
  | cons k ks ih => rw [waitCount, ih, List.sum_cons]; omega

theorem deadline (m : Nat) (xs : List Nat) :
    m - waitCount m xs = min m xs.sum := by rw [rest]; omega

theorem no_better (m d : Nat) (xs : List Nat) (jobs : d ≤ m)
    (hits : d ≤ xs.sum) : d ≤ m - waitCount m xs := by rw [deadline]; omega

end Distinctions.Observer.ReturnMiss
