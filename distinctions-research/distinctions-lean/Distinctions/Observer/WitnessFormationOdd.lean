module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# One wall on an auxiliary half-turn

An odd rule on m cells, tested on adjacent windows of m+1 uniform
independent inputs, must disagree with probability at least 1/(m+1).
The proof rotates the sample and inverts the symbol that crosses its
edge. No boundary condition on the physical process is required.
-/

namespace Distinctions.Observer.WitnessFormation.Odd
open Finset Function

variable {A : Type} {m : ℕ}
abbrev Block (A : Type) (m : ℕ) := Fin (m+1) → A
def turn (I : A → A) (x : Block A m) (j : Fin (m+1)) : A :=
  if h : j.val < m then x ⟨j.val+1, by omega⟩ else I (x 0)

def headWindow (x : Block A m) (i : Fin m) := x i.castSucc
def nextWindow (x : Block A m) (i : Fin m) := x i.succ

theorem slide (I : A → A) (x : Block A m) : headWindow (turn I x) = nextWindow x := by
  funext j
  rw [headWindow, turn, dif_pos (show j.castSucc.val < m from j.isLt)]
  rfl

theorem last (I : A → A) (x : Block A m) :
    turn I x (Fin.last m) = I (x 0) := by
  rw [turn, dif_neg (by simp)]

theorem coordinate (I : A → A) (x : Block A m) (j : ℕ) (h : j ≤ m) :
    (turn I)^[j] x 0 = x ⟨j,by omega⟩ := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply, ih _ (by omega), turn, dif_pos (by dsimp; omega)]

theorem origin (I : A → A) (x : Block A m) :
    (turn I)^[m+1] x 0 = I (x 0) := by
  rw [iterate_succ_apply, coordinate _ _ _ le_rfl]
  exact last I x

theorem half (I : A → A) (x : Block A m) :
    (turn I)^[m+1] x = I ∘ x := by
  funext j
  have a (z : Block A m) : (turn I)^[j.val] z 0 = z j :=
    coordinate I z _ (Nat.le_of_lt_succ j.isLt)
  rw [← a ((turn I)^[m+1] x), ← iterate_add_apply, Nat.add_comm, iterate_add_apply, origin, a]
  rfl

theorem injective (I : A → A) (undo : Involutive I) :
    Injective (turn I : Block A m → Block A m) := by
  intro x y eq
  have h : (turn I)^[m+1] x = (turn I)^[m+1] y := by
    rw [iterate_succ_apply, iterate_succ_apply, eq]
  rw [half, half] at h
  exact funext fun j => undo.injective (congrFun h j)

variable (rule : (Fin m → A) → Bool)
def wall (x : Block A m) : ℕ :=
  if rule (headWindow x) = rule (nextWindow x) then 0 else 1

def OddRule (I : A → A) : Prop :=
  ∀ u, rule (I ∘ u) = !(rule u)

theorem opposite (I : A → A) (x : Block A m)
    (neq : rule (headWindow x) ≠ rule (headWindow (I ∘ x))) :
    1 ≤ ∑ i ∈ range (m+1), wall rule ((turn I)^[i] x) := by
  by_contra no
  have z : ∑ i ∈ range (m+1), wall rule ((turn I)^[i] x) = 0 := by omega
  have e (j : ℕ) (hj : j ≤ m+1) :
      rule (headWindow ((turn I)^[j] x)) = rule (headWindow x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := Nat.eq_zero_of_le_zero
        ((single_le_sum (f := fun i => wall rule ((turn I)^[i] x))
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (show j < m+1 by omega))).trans z.le)
      rw [iterate_succ_apply', slide, ← ih (by omega)]
      symm
      simpa [wall] using h
  have h := e (m+1) le_rfl
  rw [half] at h
  exact neq h.symm

theorem forced (I : A → A) (odd : OddRule rule I) (x : Block A m) :
    1 ≤ ∑ i ∈ range (m+1), wall rule ((turn I)^[i] x) := by
  apply opposite rule I x
  change rule (headWindow x) ≠ rule (I ∘ headWindow x)
  rw [odd]
  cases rule (headWindow x) <;> decide

theorem bound [Fintype A] (I : A → A) (undo : Involutive I) (odd : OddRule rule I) :
    Fintype.card (Block A m) ≤ (m+1) * ∑ x, wall rule x := by
  let t := Equiv.ofBijective (turn I : Block A m → Block A m)
    (Finite.injective_iff_bijective.mp (injective I undo))
  have sum (i : ℕ) :
      ∑ x : Block A m, wall rule ((turn I)^[i] x) = ∑ x, wall rule x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [iterate_succ_apply]
      exact (t.sum_comp (fun x => wall rule ((turn I)^[i] x))).trans ih
  have h := sum_le_sum (s := univ) (fun x _ => forced rule I odd x)
  rw [sum_comm] at h
  simpa only [sum_const, card_univ, Nat.nsmul_eq_mul, mul_one, sum, card_range] using h

end Distinctions.Observer.WitnessFormation.Odd
