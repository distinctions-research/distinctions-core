module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Two occupied packets

The trit chooses where the four lies among three successive gaps
3, 3, 4. Equality between packets is a preparation cost. Every value
of either packet occurs. The gate acts on every input.
-/

namespace Distinctions.Observer.Renewal

abbrev Trit := Fin 3
abbrev Pair := Trit × Trit
abbrev Cell := Bool × Pair
def advance (x : Trit) : Trit := x + 1
def rest (b : Bool) (x : Trit) : Cell := (b,x,x)
def flying (b : Bool) (x : Trit) : Cell :=
  if b then (false,advance x,x) else (false,x,advance x)

/-- The returning order is inaccessible at launch. -/
def pulse (c : Cell) : Cell :=
  let (b,x,y) := c
  if x = y then flying b x
  else if b then c
  else if advance x = y then rest false x else rest true y

def trade (s : Bool) (c : Cell) : Cell :=
  if s then (c.1,c.2.2,c.2.1) else c

theorem pulse_twice : Function.Involutive pulse := by
  rintro ⟨b,x,y⟩
  cases b <;> fin_cases x <;> fin_cases y <;> decide

theorem trade_twice (s : Bool) : Function.Involutive (trade s) := by
  rintro ⟨b,x,y⟩
  cases s <;> rfl

theorem launch (b : Bool) (x : Trit) :
    pulse (rest b x) = flying b x := by simp [pulse,rest]

theorem empty (b : Bool) (x : Trit) :
    (pulse (rest b x)).1 = false := by rw [launch]; cases b <;> rfl

theorem in_transit (b s : Bool) (x : Trit) :
    trade s (flying b x) = flying (b ^^ s) x := by cases b <;> cases s <;> rfl

def tick (s : Bool) (c : Cell) : Cell := trade s (pulse c)

theorem two_ticks (b s t : Bool) (x : Trit) :
    tick t (tick s (rest b x)) = rest (b ^^ s) x := by
  unfold tick
  rw [launch,in_transit,← launch,pulse_twice _]
  cases t <;> rfl

theorem restore (b s : Bool) (x : Trit) :
    let c := pulse (trade s (pulse (rest b x)))
    (c.1 ^^ (b ^^ s), c.2) = (false,x,x) := by
  rw [launch,in_transit,← launch,pulse_twice _]
  cases b <;> cases s <;> rfl

def run (l : List Bool) (c : Cell) := l.foldl (fun v s => tick s v) c

theorem itinerary (l : List (Bool × Bool)) (b : Bool) (x : Trit) :
    run (l.flatMap fun p => [p.1,p.2]) (rest b x) =
      rest (l.foldl (fun v p => v ^^ p.1) b) x := by
  induction l generalizing b with
  | nil => rfl
  | cons p l ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.foldl_cons]
    change run (l.flatMap fun p => [p.1,p.2]) (tick p.2 (tick p.1 (rest b x))) = _
    rw [two_ticks,ih]

def packet (x : Trit) (i : ℕ) : Bool :=
  decide (i = 0 ∨ i = (if x = 0 then 4 else 3) ∨ i = (if x = 2 then 6 else 7))

/-- Read through the first site of the following cell. -/
def glyph (p : Pair) (i : ℕ) : Bool :=
  if i < 5 then decide (i = 0)
  else if i < 15 then packet p.1 (i-5)
  else if i < 25 then packet p.2 (i-15)
  else decide (i = 25)

theorem code_unique (p q : Pair) (h : ∀ i < 25, glyph p i = glyph q i) :
    p = q := by
  have test (x y : Trit) (a : packet x 3 = packet y 3) (b : packet x 6 = packet y 6) :
      x = y := by
    revert a b
    fin_cases x <;> fin_cases y <;> decide
  exact Prod.ext (test _ _ (h 8 (by decide)) (h 11 (by decide)))
    (test _ _ (h 18 (by decide)) (h 21 (by decide)))

end Distinctions.Observer.Renewal
