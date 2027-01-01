module

public import Distinctions.Observer.RallyGasReader
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting histories without assuming independent returns

All sums are unnormalized counts. Test functions let us compare the full
distributions of trails, including multiplicities, before taking totals.
-/

namespace Distinctions.Observer.RallyGas.Trail
open Mark State

/-- Sum a weight over all words of the specified length. -/
def words : Nat → (List Mark → Nat) → Nat
  | 0, f => f []
  | n+1, f => sum3 fun x => words n fun xs => f (x :: xs)

theorem words_congr {n : Nat} {f g : List Mark → Nat}
    (h : ∀ w : List Mark, w.length = n → f w = g w) : words n f = words n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [words]
    apply congrArg sum3
    funext x
    apply ih
    exact fun w hw => h (x :: w) (by simp [hw])

theorem words_add (n) (f g : List Mark → Nat) :
    (words n fun w => f w + g w) = words n f + words n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [words, sum3, ih]; omega

theorem words_sum (n) (f : List Mark → Mark → Nat) :
    (words n fun w => sum3 fun z => f w z) = sum3 fun z => words n fun w => f w z := by
  simp only [sum3, words_add]

/-- One reversible crossing preserves the nine input weights as a multiset. -/
theorem cell_balance (f : Mark → Mark → Nat) :
    (sum3 fun x => sum3 fun z => f (best (x,z)).1 (best (x,z)).2) =
      sum3 fun x => sum3 fun z => f x z := by
  simp only [sum3, best]
  omega

/-- Sum over the exterior letter and over all old prefixes. An entire row
has the same counting measure on its output as on its input. -/
theorem row_balance (n) (f : List Mark → Mark → Nat) :
    (words n fun w => sum3 fun z => f (roll w z).1 (roll w z).2) =
      words n fun w => sum3 fun z => f w z := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [words, roll, words_sum n]
    rw [cell_balance (fun x z => words n fun w => f (x :: (roll w z).1) (roll w z).2)]
    apply congrArg sum3
    funext x
    simpa only [words_sum n] using ih (fun w z => f (x :: w) z)

def weigh (s : Mark) (p : Bool) (i : State) (w : List Mark) (f : List Mark → Nat) :=
  if accept (scan s p i w) then f w else 0

theorem last_letters (s : Mark) (i : State) (f : List Mark → Nat) (w : List Mark)
    (hi : s ≠ b ∨ i ≠ start) :
    (sum3 fun z => match extra s z with
      | none => 0
      | some x => if accept (read s (!(stop s)) i x) then f (w ++ [x]) else 0) =
    sum3 fun x => if accept (read s (!(stop s)) i x) then f (w ++ [x]) else 0 := by
  cases s <;> cases i <;> simp [read, stop, accept, extra, sum3, Nat.add_comm] at hi ⊢

theorem scan_append (s : Mark) (n) (w : List Mark) (hw : w.length = n)
    (i : State) (x : Mark) :
    scan s (!(first s n)) i (w ++ [x]) =
    read s (!(stop s)) (scan s (!(first s n)) i w) x := by
  subst n
  induction w generalizing i with
  | nil => rfl
  | cons y ys ih =>
    simp only [scan, List.cons_append, List.length_cons, first, Bool.not_not]
    exact ih _

theorem scan_active (s : Mark) (p) (w : List Mark) (i)
    (h : w ≠ [] ∨ i ≠ start) : scan s p i w ≠ start := by
  induction w generalizing p i with
  | nil => exact h.resolve_left (by simp)
  | cons x xs ih =>
    apply ih
    right
    exact read_active _ _ _ _

theorem words_snoc (n) (f : List Mark → Nat) :
    (words n fun w => sum3 fun x => f (w ++ [x])) = words (n+1) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [words, List.cons_append]
    apply congrArg sum3
    funext x
    exact ih (fun w => f (x :: w))

def cls (s : Mark) (n : Nat) (f : List Mark → Nat) :=
  words n fun w => weigh s (first s n) start w (fun v => f (v ++ tail s))

def nextRow (s : Mark) (f : List Mark → Nat) (w : List Mark) :=
  sum3 fun z => step s w z f

/-- One actual row pushes the old prefix measure onto the new one.
All three possible incoming letters are tried. The Boolean test at the
last gate enforces both the reflection and the outgoing center mark. -/
theorem cls_next (s : Mark) (n) (hs : s ≠ b ∨ n ≠ 0) (f : List Mark → Nat) :
    cls s n (nextRow s f) = cls s (n+1) f := by
  let g := fun w => weigh s (!(first s n)) start w (fun v => f (v ++ tail s))
  let F (w : List Mark) (z : Mark) :=
    match extra s z with
    | none => 0
    | some x => g (w ++ [x])
  calc
    _ = words n (fun w => sum3 fun z => F (roll w z).1 (roll w z).2) := by
      apply words_congr
      intro w hw
      subst n
      simp only [weigh, nextRow, step_tail]
      rw [show ∀ (p : Bool) (h : Mark → Nat), (if p then sum3 h else 0) =
        sum3 (fun z => if p then h z else 0) from by
          intro p h; cases p <;> simp [sum3]]
      apply congrArg sum3
      funext z
      dsimp only [F, g, weigh, send]
      cases hx : extra s (roll w z).2 with
      | none => simp
      | some x =>
        have h := Sync.row s w (.initial _ z)
          (Or.imp_right (fun k => Or.inr (by intro hw; simp [hw] at k)) hs) hx
        simp only [h, List.append_assoc, List.cons_append, List.nil_append]
    _ = words n (fun w => sum3 (F w)) := row_balance n F
    _ = words n (fun w => sum3 fun x => g (w ++ [x])) := by
      apply words_congr
      intro w hw
      have hi : s ≠ b ∨ scan s (!(first s n)) start w ≠ start := by
        rcases hs with h|h
        · exact Or.inl h
        · exact Or.inr (scan_active _ _ _ _ (Or.inl (by intro h'; simp [h'] at hw; omega)))
      dsimp only [F, g, weigh, sum3]
      simp only [scan_append s n w hw]
      exact last_letters s _ (fun u => f (u ++ tail s)) w hi
    _ = _ := words_snoc n g

/-- The count keeps the initial trit and each exterior letter as independent
inputs. Every accepted history contributes once, even if trails coincide. -/
def histories (s : Mark) : Nat → (List Mark → Nat) → Nat
  | 0, f => f [s]
  | n+1, f => histories s n (nextRow s f)

theorem base_one (s : Mark) (f : List Mark → Nat) :
    histories s 1 f = f (match s with
    | a => [b,a]
    | b => [a,a]
    | t => [t,t]) := by
  cases s <;> simp [histories, nextRow, step, cross, goal, center, best, reflection, wall, sum3]

theorem base_two (f : List Mark → Nat) :
    histories b 2 f = f [b,b,a] + f [t,b,a] := by
  rw [histories, base_one]
  simp [nextRow, step, cross, goal, center, best, reflection, wall, sum3, Nat.add_comm]

theorem exact_trails (s : Mark) (n : Nat) (hs : s ≠ b ∨ n ≠ 0) (f : List Mark → Nat) :
    histories s (n+2) f = cls s n f := by
  induction n generalizing f with
  | zero =>
    cases s <;> simp at hs
    all_goals
      rw [histories, base_one]
      simp [nextRow, step, cross, goal, center, best, reflection, wall, sum3, cls,
        words, weigh, scan, accept, tail]
  | succ n ih =>
    by_cases h : s ≠ b ∨ n ≠ 0
    · rw [histories, ih h, cls_next s n h]
    · have hb : s = b := by simp at h; exact h.1
      have hn : n = 0 := by simp at h; exact h.2
      subst s n
      rw [histories, base_two]
      simp [nextRow, step, cross, goal, center, best, reflection, wall, sum3, cls,
        words, weigh, scan, accept, tail, first, stop, read]

end Distinctions.Observer.RallyGas.Trail
