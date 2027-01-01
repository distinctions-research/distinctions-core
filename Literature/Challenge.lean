module

public import Std

@[expose] public section

/-!
# The constant-weight greedy lexicode

Jørgensen, *On the clique covering numbers of Johnson graphs*,
arXiv:2502.15019v1, Conjecture 4.15.

Label positions from zero. At fixed weight, two sets are neighbors if they
differ by one exchange. The set containing the smaller of the exchanged labels
comes first when the increasing lists of labels are compared lexicographically.
Thus only earlier neighbors matter in a left-to-right greedy scan.
-/

namespace Lexicode

/-- A position is a binary word of fixed length, with its low bit first. -/
inductive Word : Nat → Type
  | nil : Word 0
  | cons {p} : Bool → Word p → Word (p+1)

/-- The ordinary integer label of a position of length p, from 0 to 2^p − 1. -/
def Word.label : {p : Nat} → Word p → Nat
  | 0, .nil => 0
  | _+1, .cons b x => 2*x.label + b.toNat

/-- A subset of the positions, represented by its membership table.
The two children record the subsets whose next bit is zero and one. -/
inductive Board : Nat → Type
  | leaf : Bool → Board 0
  | node {p} : Board p → Board p → Board (p+1)

/-- Number of selected positions in the table. -/
def Board.size : {p : Nat} → Board p → Nat
  | 0, .leaf b => if b then 1 else 0
  | _+1, .node s t => s.size + t.size

/-- The entry of the membership table at the given position. -/
def Board.atWord : {p : Nat} → Board p → Word p → Bool
  | 0, .leaf b, .nil => b
  | _+1, .node s t, .cons b x => if b then t.atWord x else s.atWord x

/-- Sum over all tables. Each table consists of a unique pair of child
tables, except at depth zero where it is just one Boolean. -/
def boards : (p : Nat) → (Board p → Nat) → Nat
  | 0, f => f (.leaf false) + f (.leaf true)
  | n+1, f => boards n (fun s => boards n (fun t => f (.node s t)))

/-- The binomial coefficient in Pascal's triangle. -/
def choose : Nat → Nat → Nat
  | 0, r => if r = 0 then 1 else 0
  | n+1, 0 => choose n 0
  | n+1, r+1 => choose n (r+1) + choose n r

/-- The k-th Catalan number. -/
def catalan (k : Nat) := choose (2*k) k / (k+1)

/-- The parameter k ranges over powers of two greater than one. -/
def k (n : Nat) := 2^(n+1)

variable {p : Nat}

/-- The set s is obtained from t by replacing y with the smaller label x. -/
def smallerNeighbor (s t : Board p) : Prop :=
  ∃ x y : Word p, x.label < y.label ∧
    s.atWord x = true ∧ t.atWord x = false ∧
    s.atWord y = false ∧ t.atWord y = true ∧
    ∀ z, z ≠ x → z ≠ y → s.atWord z = t.atWord z

/-- The greedy rule on r-subsets. Keep a set exactly when it has the
specified size and no previously kept neighbor. -/
def FirstFit (r : Nat) (keep : Board p → Prop) : Prop :=
  ∀ s, keep s ↔ s.size = r ∧ ¬ ∃ t, smallerNeighbor t s ∧ keep t

open Classical in
/-- Cardinality of the family selected by keep. -/
noncomputable def familySize (keep : Board p → Prop) : Nat :=
  boards p (fun s => if keep s then 1 else 0)

/-- On (k − 1)-subsets of 2k positions, the greedy family exists, is unique,
has size Catalan(k)/2 and is intersecting, including the first case k = 2. -/
theorem numbered_first_fit (n : Nat) :
    ∃ keep : Board (n+2) → Prop,
      FirstFit (k n - 1) keep ∧
      (∀ other, FirstFit (k n - 1) other → other = keep) ∧
      2 * familySize keep = catalan (k n) ∧
      ∀ s t, keep s → keep t → ∃ w, s.atWord w = true ∧ t.atWord w = true := by
  sorry

end Lexicode
