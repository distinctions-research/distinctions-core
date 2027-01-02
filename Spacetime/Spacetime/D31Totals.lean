module

public import Spacetime.D31Feedback

@[expose] public section

/-!
# A compressed test of the two endpoints

Only the sum of the two marked stars is needed. Subtract a multiple of
the fourth moment from the sixth to eliminate the nuisance variable.
The resulting single scalar bounds the lost launch weight, even if the
two endpoints have opposite errors. No individual coefficient needs
to be conserved. This is a statement about the reduced data.
-/

namespace Feedback
open Finset

variable {P V I : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] [Fintype I]
variable (slots : P → Finset V) (w r : P → ℝ) (c : P → V → I → ℝ)

noncomputable def totalAt (x : V) : ℝ := ∑ p, w p * ∑ i, c p x i

omit [DecidableEq P] in
theorem total_formula (x : V) {q : ℝ}
    (star : ∀ p, ∑ i, c p x i = if x ∈ slots p then r p * (q-1) else 0) :
    totalAt w c x = load slots w r x * (q-1) := by
  unfold load totalAt
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [star]
  split <;> simp [mul_assoc]

/-- The scalar on the right is observable from moment residuals and
the sum of two star totals. No bound on the size of a slot is needed,
only uniqueness of the slot meeting both marked endpoints. -/
theorem compressed_loss (a : P) (u v : V) (q l : ℝ) (hq : 1 < q)
    (hw : ∀ p, 0 ≤ w p) (hr : ∀ p, 0 ≤ r p)
    (only : ∀ p, u ∈ slots p → v ∈ slots p → p = a)
    (su : ∀ p, ∑ i, c p u i = if u ∈ slots p then r p * (q-1) else 0)
    (sv : ∀ p, ∑ i, c p v i = if v ∈ slots p then r p * (q-1) else 0) :
    let d := (∑ p, w p * r p) - r a
    let e₄ := -8*d - l
    let e₆ := -(80*q + 22)*d - (17*q + 4)*l
    (1-w a) * r a ≤ (e₆ - (17*q+4)*e₄)/(56*q+10)
      + (2*r a - (totalAt w c u + totalAt w c v)/(q-1)) := by
  dsimp only
  have elim (x : ℝ) :
      (-(80*q+22)*x - (17*q+4)*l - (17*q+4)*(-8*x-l))/(56*q+10) = x := by
    apply (div_eq_iff (by linarith : 56*q+10 ≠ 0)).mpr
    ring
  rw [elim, total_formula slots w r c u su, total_formula slots w r c v sv,
    ← add_mul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hq.ne')]
  exact pin_robust slots w r hw hr only (by linarith) (by linarith)

end Feedback

#print axioms Feedback.compressed_loss
