module

public import Distinctions.Observer.WitnessMergeRates
public import Distinctions.Observer.WitnessMergePhases

@[expose] public section

/-!
# A price at every binary step

From one binary date to the next, the compiler first hides every pulse,
then exposes the new mask twice. Apply the three-date bound to these
exact cuts. A temporal average is unnecessary.
-/

noncomputable section
namespace Distinctions.Observer.WitnessMerge.Shield

open Finset Real Seven
variable {I : Type} {b : ℕ} (G : Gates (I × Fin b)) (R : Readback G)

def live (n : ℕ) (x : I → Input b) (i : I) : ℝ :=
  ∑ j : Fin b, if masks G (colorsOf x) n (i,j) = true then (1:ℝ) else 0

theorem three_counts (n : ℕ) (x : I → Input b) (i : I) :
    count (compiler G R) (3*n+1) x i = 0 ∧
    count (compiler G R) (3*n+2) x i = live G (n+1) x i ∧
    count (compiler G R) (3*n+3) x i = live G (n+1) x i := by
  let r := colorsOf x
  have e (k : ℕ) (j : Fin b) : (run (compiler G R) k x i j).1 =
      (physical G r k).1 (i,j) := by rw [bridge]; rfl
  refine ⟨sum_eq_zero ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩
  · intro j _
    rw [e,(pulse G r n (i,j)).1]
    simp
  · intro j _
    rw [e]
    exact if_congr (pulse G r n (i,j)).2.1 rfl rfl
  · intro j _
    rw [e]
    exact if_congr (pulse G r n (i,j)).2.2 rfl rfl

variable [Fintype I] [DecidableEq I]

include R in
/-- Any readback of bounded reach forces the stated tradeoff on every
positive binary date, even for an orientation-sensitive gate. -/
theorem every_step (p : (I → Input b) → ℝ) (pn : ∀ x, 0 ≤ p x)
    (total : ∑ x, p x = Fintype.card (I → Input b)) (n : ℕ) :
    (Fintype.card I : ℝ) * Fintype.card (I → Input b) ≤
      6 * 4^b * (Price.cost p + 2 * log (2 * 28^b) * ∑ x, p x * ∑ i, live G (n+1) x i) := by
  let L := compiler G R
  let C := publicCount L p
  have one : C (3*n+1) = 0 := by
    unfold C publicCount L
    simp only [fun x i => (three_counts G R n x i).1, sum_const_zero, mul_zero]
  have two : C (3*n+2) = ∑ x, p x * ∑ i, live G (n+1) x i := by
    unfold C publicCount L
    simp only [fun x i => (three_counts G R n x i).2.1]
  have three : C (3*n+3) = ∑ x, p x * ∑ i, live G (n+1) x i := by
    unfold C publicCount L
    simp only [fun x i => (three_counts G R n x i).2.2]
  have h := compiled G R p pn total (3*n+1)
  dsimp only at h
  unfold C L at one two three
  rw [show 3*n+1+1 = 3*n+2 by omega, show 3*n+1+2 = 3*n+3 by omega,one,two,three] at h
  exact h.trans (le_of_eq (by ring))

end Distinctions.Observer.WitnessMerge.Shield
