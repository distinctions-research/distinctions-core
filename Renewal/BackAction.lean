module

public import Staggered

@[expose] public section

/-!
# Limits on a common matter trajectory

At pure conversion reverse particles and holes on white. The resulting
one-defect generator is the real skew adjacency times the strength.
The difference of adjacent matchings changes just one black row and
the corresponding two white rows. These equations use one real
component after removing the nonzero common coefficient.
-/
namespace BackAction

/-- If every transfer has identical action on the vector, changing the
receiver j to j+1 leaves the black and white output components unchanged.
As a mobile claimant goes around the ring, every j occurs. -/
def agrees (n : Int) (b w : Int → Int) :=
  ∀ i j, 0 < i → i < n → 0 ≤ j → j < n →
    w j - w ((j+1)%n) = 0 ∧ b i = 0

theorem fixed {n : Int} (hn : 3 ≤ n) {b w : Int → Int}
    (a : agrees n b w) {j : Int} (lo : 0 ≤ j) (hi : j < n) :
    w j = w 0 := by
  have e (k : Nat) (hk : (k:Int) < n) : w k = w 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have r := (a 1 k (by omega) (by omega) (by omega) (by omega)).1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at r
      rw [Int.natCast_succ,← ih (by omega)]
      omega
  simpa [Int.toNat_of_nonneg lo] using e j.toNat (by omega)

/-- Only four output entries of the local matching at k=0 are needed.
B1 sees two copies of W1 and one W2. W0 sees B0 and the preceding B.
W2 sees the preceding B1 and two copies of B2. -/
theorem no_defect {n : Int} (hn : 3 ≤ n) {b w d e : Int → Int}
    (a : agrees n b w) (after : agrees n d e)
    (black : d 1 = w 1 + w 2 + w 1)
    (white : e 0 = -(b 0 + b (n-1)))
    (other : e 2 = -(b 1 + b 2 + b 2)) :
    ∀ i, 0 ≤ i → i < n → b i = 0 ∧ w i = 0 := by
  have g (i : Int) (p : 0 < i) (q : i < n) :=
    (a i 0 p q (by omega) (by omega)).2
  have h := (after 1 0 (by omega) (by omega) (by omega) (by omega)).2
  rw [fixed hn a (j:=1) (by omega) (by omega),
      fixed hn a (j:=2) (by omega) (by omega)] at black
  rw [g (n-1) (by omega) (by omega)] at white
  rw [g 1 (by omega) (by omega),g 2 (by omega) (by omega),
      fixed hn after (j:=2) (by omega) (by omega)] at other
  intro i p q
  rw [fixed hn a p q]
  by_cases t : i=0
  · rw [t];omega
  · exact ⟨g i (by omega) q,by omega⟩

end BackAction
