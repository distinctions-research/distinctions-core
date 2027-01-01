module

public import Distinctions.Observer.ReturnStation

@[expose] public section

/-!
# Two uses of the same thermal ratio

Write h for the bath energy change times the inverse temperature.
Here the relation between the two reference laws is a premise. It gives
both the change in endpoint information and a bound on the weight of
successful, low-deposit paths under the left reference.
-/

noncomputable section
namespace Distinctions.Observer.ReturnArrow
open Real Finset ReturnPath

variable {Ω : Type*} [Fintype Ω] {l r h : Ω → ℝ}

theorem balance (p : Ω → ℝ) (hl : ∀ x, 0 < l x)
    (ratio : ∀ x, r x = l x * exp (-h x)) :
    cost p r - cost p l = (∑ x, p x * h x) / log 2 := by
  unfold cost
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases z : p x = 0
  · simp [z]
  rw [ratio, log_div z (mul_pos (hl x) (exp_pos _)).ne', log_div z (hl x).ne',
    log_mul (hl x).ne' (exp_pos _).ne', log_exp]
  ring

variable {I : Type*} [Fintype I] [LinearOrder I] {D M : I → Ω → Bool}

/-- A factor z is charged at each cut where neither answer was given.
The complete product is defined at z = 0 even on perfect paths. -/
theorem thermal {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1)
    (left : Scan l D M) (right : Scan (I := Iᵒᵈ) r D (opposite D M))
    (hl : ∀ x, 0 ≤ l x) (ml : ∑ x, l x = 1) (mr : ∑ x, r x = 1)
    (ratio : ∀ x, r x = l x * exp (-h x)) :
    ∑ x, l x * exp (-h x / 2) * ∏ i, penalty z (M i x) (opposite D M i x) ≤
      (root z / 2) ^ Fintype.card I := by
  have nn (x) : 0 ≤ r x := by rw [ratio]; exact mul_nonneg (hl x) (exp_pos _).le
  have key := transfer lo hi left right hl nn
    (fun x => l x * exp (-h x / 2) * ∏ i, penalty z (M i x) (opposite D M i x))
    (fun _ _ _ => rfl) (by
      intro x _
      rw [ratio, mul_pow, mul_pow, sq (exp _), ← exp_add,
        show -h x/2 + -h x/2 = -h x by ring]
      ring)
  rw [ml,mr] at key
  linarith

theorem cold_success
    (left : Scan l D M) (right : Scan (I := Iᵒᵈ) r D (opposite D M))
    (hl : ∀ x, 0 ≤ l x) (ml : ∑ x, l x = 1) (mr : ∑ x, r x = 1)
    (ratio : ∀ x, r x = l x * exp (-h x))
    (S : Finset Ω) (q : ℝ) (budget : ∀ x ∈ S, h x ≤ q)
    (valid : ∀ x ∈ S, ∀ i, ¬(M i x = true ∧ opposite D M i x = true)) :
    ∑ x ∈ S, l x ≤ exp (q / 2) * ((1 + Real.sqrt 5) / 4) ^ Fintype.card I := by
  classical
  have key := thermal (z := 0) le_rfl zero_le_one left right hl ml mr ratio
  rw [show root 0 / 2 = (1 + Real.sqrt 5) / 4 by norm_num [root]; ring] at key
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key (exp_pos (q/2)).le)
  rw [mul_sum]
  apply le_trans (b := ∑ x, if x ∈ S then l x else 0)
  · simp
  apply sum_le_sum
  intro x _
  split
  next hx =>
    have good (i) : penalty 0 (M i x) (opposite D M i x) = 1 := by
      simp [penalty,valid x hx i]
    simp_rw [good]
    rw [prod_const_one, mul_one, mul_left_comm, ← exp_add]
    exact le_mul_of_one_le_right (hl x) (one_le_exp_iff.mpr (by linarith [budget x hx]))
  next =>
    have z (i) : 0 ≤ penalty 0 (M i x) (opposite D M i x) := by
      unfold penalty
      split <;> norm_num
    exact mul_nonneg (exp_pos _).le (mul_nonneg (mul_nonneg (hl x) (exp_pos _).le)
      (prod_nonneg fun i _ => z i))

end Distinctions.Observer.ReturnArrow
