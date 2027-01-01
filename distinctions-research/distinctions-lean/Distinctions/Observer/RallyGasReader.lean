module

public import Distinctions.Observer.RallyGas

@[expose] public section

/-!
# Two alternating readers across one reversible row

A letter at the boundary crosses the entire old trail. The proof runs the
recognizer on the input and output in parallel. The invariant keeps both
reader states and the current letter. It covers rejected paths too, which
makes the induction work in both directions.
-/

namespace Distinctions.Observer.RallyGas.Trail
open Mark

inductive State where
  | start | free | block | need | dead
  deriving DecidableEq, Repr
open State

/-- False means X, true means Y. The exceptional boundary belongs to launch 1. -/
def read (s : Mark) (p : Bool) (i : State) (x : Mark) : State :=
  if i = dead then dead
  else if i = start ∧ s = b then
    if x = (if p then b else a) then free
    else if x = (if p then t else b) then need else dead
  else if x = (if p then a else t) ∧ i ≠ need then free
  else if x = (if p then t else b) ∧ i ≠ block then block else dead

def accept : State → Bool
  | dead | need => false
  | _ => true

def scan (s : Mark) (p : Bool) (i : State) : List Mark → State
  | [] => i
  | x :: xs => scan s (!p) (read s p i x) xs

/-- Each step of a row flips the type of the corresponding output position. -/
def roll : List Mark → Mark → List Mark × Mark
  | [], z => ([], z)
  | x :: xs, z =>
    let d := best (x,z)
    let r := roll xs d.2
    (d.1 :: r.1, r.2)

/-- The outgoing trail ends with one of two fixed triples. -/
def tail (s : Mark) := if s = t then [t,t,t] else [a,b,a]

/-- Required carry at the new center for a constrained turn. -/
def goal (s : Mark) := if s = t then a else t
def center (s : Mark) := if s = t then t else a

/-- Same row, also recording whether its last crossing was a reflection. -/
def cross : List Mark → Mark → List Mark × Mark × Bool
  | [], z => ([], z, false)
  | [x], z => ((best (x,z)).1 :: [], (best (x,z)).2, reflection x z)
  | x :: y :: xs, z =>
    let d := best (x,z)
    let r := cross (y :: xs) d.2
    (d.1 :: r.1, r.2)

def step (s : Mark) (w : List Mark) (z : Mark) (f : List Mark → Nat) : Nat :=
  let r := cross w z
  if r.2.2 && r.2.1 == goal s then f (r.1 ++ [center s]) else 0

/-- For each possible carry into the last three gates, the extra output letter
or a failed constraint. -/
def extra : Mark → Mark → Option Mark
  | t, a => none
  | t, b => some t
  | t, t => some a
  | _, a => some t
  | _, b => none
  | _, t => some b

def send (s : Mark) (w : List Mark) (z : Mark) (f : List Mark → Nat) :=
  match extra s z with
  | some x => f (w ++ x :: tail s)
  | none => 0

theorem step_tail (s : Mark) (w : List Mark) (z : Mark) (f : List Mark → Nat) :
    step s (w ++ tail s) z f = send s (roll w z).1 (roll w z).2 f := by
  induction w generalizing z f with
  | nil => cases s <;> cases z <;> rfl
  | cons x xs ih =>
    refine Eq.trans ?_ (Eq.trans
      (ih (best (x,z)).2 (fun v => f ((best (x,z)).1 :: v))) ?_)
    · have h : xs ++ tail s ≠ [] := by cases s <;> simp [tail]
      simp only [List.cons_append, step]
      cases he : xs ++ tail s with
      | nil => contradiction
      | cons => simp only [cross, List.cons_append]
    · simp only [send, roll, List.cons_append]

/-- The 46 reachable combinations for the exceptional boundary also cover
both ordinary boundaries. Unrestricted start and dead pairs account for
twelve combinations. The rest constrain the carry as well as the readers. -/
inductive Sync : Bool → State → State → Mark → Prop
  | initial (p z) : Sync p start start z
  | sink (p z) : Sync p dead dead z
  | xbfa : Sync false block free a
  | xbfb : Sync false block free b
  | xbxa : Sync false block dead a
  | xfba : Sync false free block a
  | xfbt : Sync false free block t
  | xffb : Sync false free free b
  | xfft : Sync false free free t
  | xfrb : Sync false free need b
  | xfxa : Sync false free dead a
  | xrfa : Sync false need free a
  | xrxa : Sync false need dead a
  | xrxb : Sync false need dead b
  | xxba : Sync false dead block a
  | xxbb : Sync false dead block b
  | xxfa : Sync false dead free a
  | xxra : Sync false dead need a
  | xxrt : Sync false dead need t
  | ybfb : Sync true block free b
  | ybft : Sync true block free t
  | ybxb : Sync true block dead b
  | yfba : Sync true free block a
  | yfbb : Sync true free block b
  | yffa : Sync true free free a
  | yfft : Sync true free free t
  | yfrt : Sync true free need t
  | yfxb : Sync true free dead b
  | yrfb : Sync true need free b
  | yrxb : Sync true need dead b
  | yrxt : Sync true need dead t
  | yxbb : Sync true dead block b
  | yxbt : Sync true dead block t
  | yxfb : Sync true dead free b
  | yxra : Sync true dead need a
  | yxrb : Sync true dead need b

theorem Sync.next {p i j z} (h : Sync p i j z) (s x : Mark) :
    Sync (!p) (read s p i x) (read s (!p) j (best (x,z)).1) (best (x,z)).2 := by
  cases h with
  | initial p z => cases s <;> cases x <;> cases p <;> cases z <;> constructor
  | sink p z => exact .sink _ _
  | _ => cases x <;> constructor

/-- A position just beyond the old prefix has opposite type to the
last position of the new prefix. -/
def stop (s : Mark) : Bool := !(s == t)

theorem Sync.finish {p i j z} (h : Sync p i j z) (s : Mark)
    (hp : p = stop s) (hs : s ≠ b ∨ i ≠ start) {x} (hx : extra s z = some x) :
    accept i = accept (read s (!p) j x) := by
  cases h with
  | initial p z =>
    subst p
    cases s <;> cases z <;> simp [extra] at hx hs <;> subst x <;> rfl
  | sink => rfl
  | _ =>
    cases s <;> simp [extra, stop] at hp hx <;> subst x <;> rfl

/-- Type of the first position of a prefix of length n. -/
def first (s : Mark) : Nat → Bool
  | 0 => stop s
  | n+1 => !(first s n)

theorem read_active (s : Mark) (p : Bool) (i : State) (x : Mark) : read s p i x ≠ start := by
  unfold read
  repeat' first | split | decide

theorem Sync.row (s : Mark) (w : List Mark) {i j z}
    (h : Sync (first s w.length) i j z)
    (hs : s ≠ b ∨ i ≠ start ∨ w ≠ []) {x} (hx : extra s (roll w z).2 = some x) :
    accept (scan s (first s w.length) i w) =
      accept (scan s (!(first s w.length)) j ((roll w z).1 ++ [x])) := by
  induction w generalizing i j z with
  | nil => exact h.finish s rfl (by simp_all only [ne_eq, not_true_eq_false, or_false]) hx
  | cons y ys ih =>
    simp only [List.length_cons, first, Bool.not_not, scan, roll, List.cons_append] at h hx ⊢
    have k := h.next s y
    simp only [Bool.not_not] at k
    apply ih k _ hx
    right
    left
    exact read_active _ _ _ _

end Distinctions.Observer.RallyGas.Trail
