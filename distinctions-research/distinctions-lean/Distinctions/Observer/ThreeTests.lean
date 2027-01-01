module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Three tests determine both time directions

Write S for a free stroke and U for its inverse. The relation
S + U = 2c I makes the orbit of any test satisfy a third-order recurrence.
Thus commutation with the present test and the next two propagates to
every integer time. The passage from preserved probabilities to commutation
for sharp tests is a separate step.
-/

namespace Distinctions.Observer.ThreeTests

variable {R : Type*} [Ring R]

/-- The test seen n strokes ahead, with U the inverse of S. -/
def probe (S U P : R) (n : ℕ) : R := U ^ n * P * S ^ n

@[simp] theorem probe_zero (S U P : R) : probe S U P 0 = P := by
  simp [probe]

theorem probe_succ (S U P : R) (n : ℕ) :
    probe S U P (n + 1) = U * probe S U P n * S := by
  simp only [probe, pow_succ' U, pow_succ S, mul_assoc]

theorem probe_add (S U P : R) (n m : ℕ) :
    probe S U (probe S U P n) m = probe S U P (n + m) := by
  unfold probe
  rw [show U ^ (n + m) = U ^ m * U ^ n by rw [Nat.add_comm, pow_add], pow_add]
  simp only [mul_assoc]

theorem undo (P : R) {S U : R} (hUS : U * S = 1) :
    U * (S * P * U) * S = P := by
  rw [← mul_assoc, ← mul_assoc, hUS, one_mul, mul_assoc, hUS, mul_one]

variable [Algebra ℝ R] {S U K : R} {c : ℝ}

/-- Reconstruct the preceding test from the three consecutive probes.
No idempotence or self-adjointness of P is needed for the identity. -/
theorem previous (P : R) (hUS : U * S = 1) (h : S + U = (2 * c) • (1 : R)) :
    S * P * U = (4 * c ^ 2 - 1) • (P - probe S U P 1) + probe S U P 2 := by
  have hs : S ^ 2 = (2 * c) • S - 1 := by
    rw [sq, eq_sub_iff_add_eq, ← hUS, ← add_mul, h, smul_mul_assoc, one_mul]
  have hu : U ^ 2 = (2 * c) • U - 1 := by
    rw [sq, eq_sub_iff_add_eq, ← hUS, ← mul_add, add_comm U S, h, mul_smul_comm, mul_one]
  conv_lhs =>
    lhs
    lhs
    rw [eq_sub_of_add_eq h]
  conv_lhs =>
    rhs
    rw [eq_sub_of_add_eq ((add_comm U S).trans h)]
  rw [show 4 * c ^ 2 - 1 = (2 * c) * (2 * c) - 1 by ring]
  simp only [probe, pow_one, hs, hu, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, sub_smul, one_smul, smul_sub, smul_smul]
  abel

/-- For a rotation, the coefficient is the double-angle expression. -/
theorem previous_rotation (P : R) (β : ℝ) (hUS : U * S = 1)
    (h : S + U = (2 * Real.cos β) • (1 : R)) :
    S * P * U = (1 + 2 * Real.cos (2 * β)) • (P - probe S U P 1) + probe S U P 2 := by
  rw [previous P hUS h, Real.cos_two_mul,
    show 1 + 2 * (2 * Real.cos β ^ 2 - 1) = 4 * Real.cos β ^ 2 - 1 by ring]

private theorem commute_scale {X : R} (a : ℝ) (hx : Commute K X) : Commute K (a • X) := by
  change K * (a • X) = (a • X) * K
  rw [mul_smul_comm, smul_mul_assoc, hx.eq]

/-- A single operator commuting with all three tests also commutes with
the test transported one stroke backward. -/
theorem commute_previous (P : R) (hUS : U * S = 1) (h : S + U = (2 * c) • (1 : R))
    (h0 : Commute K P) (h1 : Commute K (probe S U P 1)) (h2 : Commute K (probe S U P 2)) :
    Commute K (S * P * U) := by
  rw [previous P hUS h]
  exact (commute_scale _ (h0.sub_right h1)).add_right h2

/-- The sum relation makes a one-sided inverse two-sided. -/
theorem inverse (hUS : U * S = 1) (h : S + U = (2 * c) • (1 : R)) : S * U = 1 := by
  have hcomm : S * U = U * S := by
    rw [eq_sub_of_add_eq h, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one]
  exact hcomm.trans hUS

/-- The same relation solves for the next probe at every time. -/
theorem recurrence (P : R) (hUS : U * S = 1) (h : S + U = (2 * c) • (1 : R)) (n : ℕ) :
    probe S U P (n + 3) = probe S U P n -
      (4 * c ^ 2 - 1) • (probe S U P (n + 1) - probe S U P (n + 2)) := by
  have he := previous (probe S U P (n + 1)) hUS h
  rw [probe_add, probe_add] at he
  conv_lhs at he =>
    rw [probe_succ, undo _ (inverse hUS h)]
  exact eq_sub_of_add_eq' he.symm

/-- Commutation propagates along the entire forward orbit. -/
theorem commute_future (P : R) (hUS : U * S = 1) (h : S + U = (2 * c) • (1 : R))
    (h0 : Commute K P) (h1 : Commute K (probe S U P 1)) (h2 : Commute K (probe S U P 2))
    (n : ℕ) : Commute K (probe S U P n) := by
  suffices ht : Commute K (probe S U P n) ∧ Commute K (probe S U P (n + 1)) ∧
      Commute K (probe S U P (n + 2)) from ht.1
  induction n with
  | zero => exact ⟨by simpa using h0, h1, h2⟩
  | succ n ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    change Commute K (probe S U P (n + 3))
    rw [recurrence P hUS h]
    exact ih.1.sub_right (commute_scale _ (ih.2.1.sub_right ih.2.2))

/-- The three forward probes also determine the entire backward orbit. -/
theorem commute_past (P : R) (hUS : U * S = 1) (h : S + U = (2 * c) • (1 : R))
    (h0 : Commute K P) (h1 : Commute K (probe S U P 1)) (h2 : Commute K (probe S U P 2))
    (n : ℕ) : Commute K (probe U S P n) := by
  have hp := commute_previous P hUS h h0 h1 h2
  have he : probe S U (S * P * U) 1 = P := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, probe_succ, probe_zero, undo P hUS]
  have he' : probe S U (S * P * U) 2 = probe S U P 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, probe_succ, he]
    simp [probe]
  apply commute_future P (inverse hUS h) ((add_comm U S).trans h) h0 _ _ n
  · simpa [probe] using hp
  · rw [show (2 : ℕ) = 1 + 1 from rfl, probe_succ]
    simp only [probe, pow_one]
    exact commute_previous (S * P * U) hUS h hp (he.symm ▸ h0) (he'.symm ▸ h1)

/-- A free stroke generated by a complex structure on the real space. -/
noncomputable def stroke (J : R) (β : ℝ) : R :=
  Real.cos β • (1 : R) + Real.sin β • J

theorem stroke_sum (J : R) (β : ℝ) :
    stroke J β + stroke J (-β) = (2 * Real.cos β) • (1 : R) := by
  rw [stroke, stroke, Real.cos_neg, Real.sin_neg, neg_smul, two_mul, add_smul]
  abel

theorem stroke_inverse (J : R) (β : ℝ) (hJ : J ^ 2 = -1) :
    stroke J (-β) * stroke J β = 1 := by
  have he : Real.cos β ^ 2 • (1 : R) + Real.sin β ^ 2 • (1 : R) = 1 := by
    rw [← add_smul, Real.cos_sq_add_sin_sq, one_smul]
  rw [stroke, stroke, Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg,
    sub_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
    mul_comm (Real.sin β) (Real.cos β), ← sq J, ← sq (Real.cos β), ← sq (Real.sin β),
    hJ, smul_neg]
  exact Eq.trans (by abel) he

/-- For a native rotation both ingredients of the recurrence are automatic. -/
theorem stroke_previous (P J : R) (β : ℝ) (hJ : J ^ 2 = -1) :
    stroke J β * P * stroke J (-β) =
      (1 + 2 * Real.cos (2 * β)) • (P - probe (stroke J β) (stroke J (-β)) P 1) +
        probe (stroke J β) (stroke J (-β)) P 2 :=
  previous_rotation P β (stroke_inverse J β hJ) (stroke_sum J β)

end Distinctions.Observer.ThreeTests
