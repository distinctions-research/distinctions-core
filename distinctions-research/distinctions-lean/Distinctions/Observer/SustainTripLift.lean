module

public import Distinctions.Observer.SustainTrip

@[expose] public section

/-!
# Every parity strip lifts to a legal four-letter history

Choose the first two colors of each new column with the prescribed
parities. The neighbor equation supplies every subsequent color, and
the parity recurrence guarantees that the lift remains correct.
-/

namespace Distinctions.Observer.WitnessTurn.Route.Trip

local infixl:65 " ⊞ " => add

abbrev Trace := ℕ → Color

def code (b : Bool) : Color := if b then 1 else 0

theorem flag_code (b : Bool) : turns (code b) = b := by cases b <;> rfl

def label (a : Trace) (t : ℕ) := S (a t) ⊞ a (t+1)

def control (a : Trace) (t : ℕ) := S (a t) ⊞ label a (t+1)

def next (a : Trace) (x y : Color) : Trace
  | 0 => x
  | 1 => y
  | t+2 => (S (next a x y t) ⊞ S (next a x y (t+1))) ⊞ label a t

theorem follows (a : Trace) (x y : Color) (t : ℕ) :
    control (next a x y) t = label a t := by
  have f : ∀ x y z : Color, x ⊞ (y ⊞ ((x ⊞ y) ⊞ z)) = z := by decide
  exact f (S (next a x y t)) (S (next a x y (t+1))) (label a t)

theorem next_flag {a : Trace} {b : Row}
    (h : Adjacent (fun t => turns (a t)) b) (t : ℕ) :
    turns (next a (code (b 0)) (code (b 1)) t) = b t := by
  let c := next a (code (b 0)) (code (b 1))
  have par : ∀ x y : Color, turns (x ⊞ y) = (turns x ^^ turns y) := by decide
  have sw : ∀ x : Color, turns (S x) = turns x := by decide
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 => exact flag_code _
    | 1 => exact flag_code _
    | t+2 =>
      change turns ((S (c t) ⊞ S (c (t+1))) ⊞ (S (a t) ⊞ a (t+1))) = b (t+2)
      simp only [par,sw,c,ih t (by omega),ih (t+1) (by omega),h t]
      exact (show ∀ x y : Bool, (x ^^ (x ^^ y)) = y by decide) _ _

def rows (e : Field) : ℕ → Trace
  | 0 => fun t => code (e 0 t)
  | j+1 => next (rows e j) (code (e (j+1) 0)) (code (e (j+1) 1))

def paint (e : Field) : Patch := fun j t => (rows e j t, label (rows e j) t)

theorem colored (e : Field) (d : ℕ) : Wired (paint e) (fun j => control (rows e j)) d := by
  constructor
  · intro j _ t _
    have f : ∀ x y z : Color,
        Four.step (S x ⊞ z) (y,z) = (x,S x ⊞ y) := by decide
    exact f (rows e j t) (rows e j (t+1)) (label (rows e j) (t+1))
  · intro j _ t _
    exact follows (rows e j) _ _ t

theorem reads {e : Field} {d : ℕ} (h : Strip e d) (j : ℕ) (le : j ≤ d) :
    flags (paint e) j = e j := by
  induction j with
  | zero => exact funext fun t => flag_code _
  | succ j ih =>
    have a := h j le
    rw [← ih (by omega)] at a
    exact funext fun t => next_flag (a := rows e j) a t

theorem journey (d : ℕ) (pos : 0 < d) :
    ∃ (p : Patch) (u : ℕ → ℕ → Color), Wired p u d ∧ Qualifies (flags p) d := by
  obtain ⟨e,h,q⟩ := itinerary d pos
  refine ⟨_,_,colored e d,pos,?_,?_,?_,?_,?_,?_⟩
  · rw [reads h d le_rfl]
    exact q.launch
  · rw [reads h 0 (Nat.zero_le d)]
    exact q.left
  · rw [reads h 0 (Nat.zero_le d)]
    exact q.depart
  · intro t a b
    rw [reads h 0 (Nat.zero_le d)]
    exact q.wait t a b
  · intro j a b
    rw [reads h j b.le]
    exact q.out j a b
  · intro j a b
    rw [reads h j b.le]
    exact q.back j a b

theorem positive (d : ℕ) (pos : 0 < d) : 0 < Fintype.card (OnRoute (population d) d) := by
  obtain ⟨_,_,w,q⟩ := journey d pos
  exact population_positive w q

end Distinctions.Observer.WitnessTurn.Route.Trip
