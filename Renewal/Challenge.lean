module

public import Std

@[expose] public section

/-!
# Two endpoint reports certify turnover on a ring

There are n seats and n − 1 named claimants. Each move consists of sliding
one neighbor of the vacancy into it. The two claimants initially adjacent to
the vacancy each read one bit at each of two observations. If the bits agree
at each observation and their common value changes, every claimant has
changed seats. Agreement can fail, and a silent test is inconclusive.
-/

namespace Vacancy

/-- Valid indices for either claimants plus the vacancy, or seats. -/
abbrev Slot (n i : Int) := 0 ≤ i ∧ i < n

/-- Allowed remainder on division by the number of claimants n − 1. -/
abbrev Part (n r : Int) := 0 ≤ r ∧ r < n-1

/-- Index zero gives the vacant seat. Indices 1 through n − 1 give claimant seats. -/
abbrev Board := Int → Int

/-- Unwrapped positions after r moves from the reference arrangement,
with index zero reserved for the vacancy. -/
def height (n r i : Int) :=
  if i = 0 then n-r else if n-r ≤ i then i+1 else i

/-- Shift the positions by s modulo n. Invalid indices are assigned −1. -/
def board (n s r : Int) : Board := fun i =>
  if 0 ≤ i ∧ i < n then (s + height n r i) % n else -1

/-- Closed formula for the table at signed net displacement k.
A complete sweep has n − 1 moves. Division uses nonnegative remainders. -/
def state (n k : Int) := board n (k/(n-1)) (k%(n-1))

/-- The restriction to valid indices is a bijection onto the seats. -/
def matching (n : Int) (f : Board) :=
  (∀ i, Slot n i → Slot n (f i)) ∧
  (∀ i j, Slot n i → Slot n j → f i = f j → i = j) ∧
  (∀ a, Slot n a → ∃ i, Slot n i ∧ f i = a)

/-- For d = 1 or −1, slide the claimant in the seat d behind the vacancy
into the vacancy, leaving that claimant's previous seat empty. -/
def step (n d : Int) (f : Board) : Board := fun i =>
  if i=0 then (f 0 - d)%n
  else if f i = (f 0 - d)%n then f 0 else f i

/-- Tables obtained from the reference arrangement by any finite sequence
of slides. Reversals are allowed at every move. -/
inductive Reach (n : Int) : Board → Prop where
  | begin : Reach n (state n 0)
  | plus {f} : Reach n f → Reach n (step n 1 f)
  | minus {f} : Reach n f → Reach n (step n (-1) f)

/-- The reachable tables form precisely one cycle of length n(n − 1).
Index zero starts vacant, every claimant starts in its own seat, and
opposite slides increment and decrement the same coordinate. -/
theorem slide_cycle (n : Int) (hn : 3 ≤ n) :
    (∀ i, Slot n i → state n 0 i = i) ∧
    (∀ k, matching n (state n k)) ∧
    (∀ k, step n 1 (state n k) = state n (k+1)) ∧
    (∀ k, step n (-1) (state n k) = state n (k-1)) ∧
    (∀ k l, state n k = state n l ↔ k % (n*(n-1)) = l % (n*(n-1))) ∧
    (∀ f, Reach n f ↔ ∃ k, f = state n k) := by
  sorry

end Vacancy

namespace Receiver
open Vacancy

/-- The four seat marks repeat in the order 0, 1, 2, 3. -/
def mark (i : Int) := i%4

/-- Difference between the current and initial marks, reduced modulo four. -/
def contrast (i w : Int) := (mark w - mark i)%4

/-- A single bit, zero for differences 0,1 and one for differences 2,3. -/
def seen (i w : Int) := contrast i w / 2

/-- Bit reported by claimant i at signed displacement k. -/
def label (n k i : Int) := seen i (state n k i)

/-- The two endpoint claimants report the same bit. -/
def agreeAt (n k : Int) := label n k 1 = label n k (n-1)

/-- Agreement at each observation, with a change of the common bit. -/
def completed (n k l : Int) :=
  agreeAt n k ∧ agreeAt n l ∧ label n k 1 ≠ label n l 1

/-- Signed displacements whose quotient by n − 1 is 2j or −2j. -/
def band (n j k : Int) : Prop :=
  ∃ s r, (s=2*j ∨ s= -(2*j)) ∧ Part n r ∧ k = (n-1)*s+r

variable {n k l : Int}

/-- An affirmative two-endpoint test certifies a different final seat
for every claimant, at any pair of signed displacements. -/
theorem sound (hn : 3 ≤ n) (p : 4 ∣ n) (h : completed n k l) :
    ∀ i, 0 < i → i < n → state n k i ≠ state n l i := by
  sorry

/-- The test is affirmative between any two consecutive bands.
In particular k = 0 and l = 2(n − 1) always work. -/
theorem visited (hn : 4 ≤ n) (p : 4 ∣ n) {j : Int}
    (a : band n j k) (b : band n (j+1) l) : completed n k l := by
  sorry

/-- The certificate stated directly for two reachable tables. The observers
do not need the signed displacements, elapsed time, or directions of motion. -/
theorem reachable_sound (hn : 4 ≤ n) (p : 4 ∣ n) (f g : Board)
    (hf : Reach n f) (hg : Reach n g)
    (before : seen 1 (f 1) = seen (n-1) (f (n-1)))
    (after : seen 1 (g 1) = seen (n-1) (g (n-1)))
    (flip : seen 1 (f 1) ≠ seen 1 (g 1)) :
    ∀ i, 0 < i → i < n → f i ≠ g i := by
  sorry

end Receiver
