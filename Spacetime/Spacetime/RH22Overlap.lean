module

public import Std

@[expose] public section

/-! Anonymous exchange. The stationary estimates and path comparisons
remain paper proofs. The results below concern an arbitrary resident edge. -/
namespace ReturnHome22.Overlap

abbrev Pair := Bool × Bool
def parity (x : Pair) := x.1 ^^ x.2
def move (x incidence : Pair) : Pair := (x.1 ^^ incidence.1, x.2 ^^ incidence.2)
def change (x y : Pair) := parity x ^^ parity y

theorem incidence_law (x f : Pair) : change x (move x f) = parity f := by
  rcases x with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem compose (x y z : Pair) :
    (change x y ^^ change y z) = change x z := by
  unfold change
  cases parity x <;> cases parity y <;> cases parity z <;> decide

def applyMoves : Pair → List Pair → Pair
| x, [] => x
| x, f :: fs => applyMoves (move x f) fs

def exchanges : List Pair → Bool
| [] => false
| f :: fs => parity f ^^ exchanges fs

theorem terminal (x : Pair) (fs : List Pair) :
    exchanges fs = change x (applyMoves x fs) := by
  induction fs generalizing x with
  | nil => simp [applyMoves, exchanges, change]
  | cons f fs ih =>
    rw [exchanges, applyMoves, ih, ← incidence_law x f, compose]

theorem agree (x : Pair) (f g : List Pair)
    (h : applyMoves x f = applyMoves x g) :
    exchanges f = exchanges g := by
  rw [terminal x f, terminal x g, h]

theorem restored (x : Pair) (f : List Pair) (h : applyMoves x f = x) :
    exchanges f = false := by
  rw [terminal x f, h]
  simp [change]

variable {α : Type}

def exchange (c : Bool) (p : α × α) := if c then (p.2,p.1) else p
theorem exact_permutation (x y z : Pair) (w : α × α) :
    exchange (change y z) (exchange (change x y) w) = exchange (change x z) w := by
  rw [← compose x y z]
  cases change x y <;> cases change y z <;> rfl

theorem service (x : Pair) (f : List Pair) (w : α × α)
    (h : parity x ≠ parity (applyMoves x f)) :
    exchange (exchanges f) w = (w.2,w.1) := by
  rw [terminal x f]
  unfold change
  revert h
  cases parity x <;> cases parity (applyMoves x f) <;> simp [exchange]

#print axioms incidence_law
#print axioms compose
#print axioms terminal
#print axioms agree
#print axioms restored
#print axioms exact_permutation
#print axioms service
end ReturnHome22.Overlap
