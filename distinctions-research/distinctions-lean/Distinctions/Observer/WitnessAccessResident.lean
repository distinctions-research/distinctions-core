module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Transport around a busy exchange

Contracting the two middle matrix indices turns a tensor of two operators
into their product. This bypasses any need for a minimal Schmidt expansion.
-/

namespace Distinctions.Observer.WitnessAccess.Resident

open scoped Kronecker

section Routes

variable {A : Type*} [Ring A]

/-- A completed route agrees on both signal sectors exactly when the
relative operation travels through the intermediate resident operation. -/
theorem delivery_iff_transport {V W V' W' : A} (M : A)
    (hv : V' * V' = 1) (hw : W * W = -1) :
    V' * M * V = -(W' * M * W) ↔ (V' * W') * M = M * (V * W) := by
  constructor
  · intro h
    have e := congrArg (fun z => V' * z * W) h
    simp only [← mul_assoc, hv, one_mul, mul_neg, neg_mul] at e
    simpa only [mul_assoc, hw, mul_neg, mul_one, neg_neg] using e.symm
  · intro h
    have e := congrArg (fun z => V' * z * W) h
    simp only [← mul_assoc, hv, one_mul] at e
    rw [mul_assoc _ W W, hw, mul_neg, mul_one] at e
    exact (neg_eq_iff_eq_neg.mp e.symm)

/-- Replacing a triplet turn by a singlet inserts its relative operation C.
For a reversible turn this succeeds precisely when the overlapping controls commute. -/
theorem changed_turn_iff_commutes {R S M L : A} (C : A)
    (left : L * M = 1) (base : S * M = M * R) :
    S * (M * C) = (M * C) * R ↔ R * C = C * R := by
  rw [← mul_assoc, base, mul_assoc, mul_assoc]
  constructor
  · intro h
    simpa only [← mul_assoc, left, one_mul] using congrArg (L * ·) h
  · exact fun h => congrArg (M * ·) h

/-- Only the two single substitutions must be checked once the base route works. -/
theorem double_turn {R S M L C D : A} (left : L * M = 1) (base : S * M = M * R)
    (first : S * (M * C) = (M * C) * R) (second : S * (M * D) = (M * D) * R) :
    S * (M * (C * D)) = (M * (C * D)) * R := by
  apply (changed_turn_iff_commutes _ left base).mpr
  rw [← mul_assoc, (changed_turn_iff_commutes C left base).mp first,
    mul_assoc, (changed_turn_iff_commutes D left base).mp second, mul_assoc]

/-- Once crossing fixes the relative operation, its square is forced. -/
theorem phase_square {V W : A} (hv : V * V = 1) (hw : W * W = -1)
    (fixed : V * (V * W) * V = V * W) : (V * W) * (V * W) = -1 := by
  rw [← mul_assoc, hv, one_mul] at fixed
  rw [← mul_assoc, ← fixed, mul_assoc W V V, hv, mul_one, hw]

end Routes

section Crossing

variable {K I J : Type*} [CommSemiring K] [Fintype I] [Fintype J]

/-- A linear contraction of two copies of one pair space. -/
def contract (T : Matrix (I × I) (I × I) K) : Matrix I I K :=
  Matrix.of fun i l => ∑ j, T (i,j) (j,l)

theorem contract_products (X Y : J → Matrix I I K) :
    contract (∑ t, X t ⊗ₖ Y t) = ∑ t, X t * Y t := by
  ext i l
  simp only [contract, Matrix.of_apply, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.mul_apply]
  exact Finset.sum_comm

/-- In pair order (a,d) and (c,b) the input is X ⊗ Y and the output Y ⊗ X.
Each X acts on the first resident, each Y on the second. Contracting the two
copies recovers the relative operation on a single pair. -/
theorem crossing_fixed [DecidableEq I] (X Y : J → Matrix I I K) (V : Matrix I I K)
    (hv : V * V = 1) (locality : ∀ t, Y t * X t = X t * Y t)
    (cross : (V ⊗ₖ V) * (∑ t, X t ⊗ₖ Y t) * (V ⊗ₖ V) = ∑ t, Y t ⊗ₖ X t) :
    V * (∑ t, X t * Y t) * V = ∑ t, X t * Y t := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Matrix.mul_kronecker_mul] at cross
  have h := congrArg contract cross
  rw [contract_products, contract_products] at h
  have collapse (a b : Matrix I I K) : V * a * V * (V * b * V) = V * (a * b) * V := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ V V, hv, mul_one, mul_assoc V a b]
  simpa only [collapse, locality, Finset.mul_sum, Finset.sum_mul] using h

end Crossing

end Distinctions.Observer.WitnessAccess.Resident
