module

public import Distinctions.Observer.DeadlineOptimal

@[expose] public section

/-!
# The relaxed charge game

Allow one of four moves per missed block. A controller can take
one loss on both sides, take two on one side, or let the adversary
choose which side takes a single loss. This relaxation omits the
encoder and the timing of reports.
-/

namespace Distinctions.Observer.Deadline

def Can : ℕ → ℕ → ℕ → Prop
  | 0, _, _ => True
  | n+1, x, y =>
    (1 ≤ x ∧ 1 ≤ y ∧ Can n (x-1) (y-1)) ∨
    (2 ≤ x ∧ Can n (x-2) y) ∨
    (2 ≤ y ∧ Can n x (y-2)) ∨
    (1 ≤ x ∧ 1 ≤ y ∧ Can n (x-1) y ∧ Can n x (y-1))

theorem budget (n x y : ℕ) : Can n x y ↔ 2*n ≤ potential x y := by
  induction n generalizing x y with
  | zero => simp [Can]
  | succ n ih =>
    simp only [Can,ih,potential]
    constructor
    · rintro (⟨_,_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_,_,_⟩) <;> omega
    · intro h
      by_cases hx : x = 0
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      by_cases hy : y = 0
      · exact Or.inr (Or.inl (by omega))
      exact Or.inr (Or.inr (Or.inr (by omega)))

/-- The extra freedom of the game buys no slack over actual
distributed binary coding, even with unequal budgets. -/
theorem tight (ds : List Bool) (a b : Bool) (x y : ℕ) :
    Can (gaps ds) x y ↔ ∃ A B : Strategy ds, Safe A B a b x y :=
  (budget _ _ _).trans (asymmetric ds a b x y).symm

end Distinctions.Observer.Deadline
