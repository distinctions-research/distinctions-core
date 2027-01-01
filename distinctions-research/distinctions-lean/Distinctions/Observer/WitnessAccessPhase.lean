module

public import Distinctions.Observer.WitnessAccessResident
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

/-!
# A single crossed delivery quantizes the relative phase

Use the same finite product expansion on every pair of ports. The delivery
condition can then be checked in pair order (a,d) and (c,b).
-/

namespace Distinctions.Observer.WitnessAccess.Resident

open scoped Kronecker

/-- Unitary R with square −1 has the form J D for a self-adjoint
involution D, where J represents multiplication by the imaginary unit. -/
theorem sign_factor {A : Type*} [Ring A] [StarRing A] {R J : A}
    (square : R * R = -1) (unitary : star R * R = 1)
    (imag : J * J = -1) (skew : star J = -J) (central : J * R = R * J) :
    ∃ D : A, R = J * D ∧ star D = D ∧ D * D = 1 := by
  have anti : star R = -R := by
    have h := congrArg (· * R) unitary
    change star R * R * R = 1 * R at h
    rw [mul_assoc, square, mul_neg, mul_one, one_mul] at h
    exact neg_eq_iff_eq_neg.mp h
  refine ⟨-(J * R), ?_, ?_, ?_⟩
  · rw [mul_neg, ← mul_assoc, imag, neg_mul, one_mul, neg_neg]
  · rw [star_neg, star_mul, anti, skew, neg_mul_neg, central]
  · rw [neg_mul_neg, ← mul_assoc, mul_assoc J R J, ← central,
      ← mul_assoc J J R, imag, neg_mul, one_mul, neg_mul, square, neg_neg]

section
variable {K I T : Type*} [CommRing K] [Fintype I] [DecidableEq I] [Fintype T]

/-- The paired variables are the operators on the input and output ports,
written on the full four-resident space. Only the all-triplet turn is needed. -/
theorem delivered_square (X Y : T → Matrix I I K) (V W : Matrix I I K)
    (Vin Win Vout Wout : Matrix (I × I) (I × I) K)
    (hv : V * V = 1) (hw : W * W = -1)
    (hvout : Vout * Vout = 1) (hwin : Win * Win = -1)
    (locality : ∀ t, Y t * X t = X t * Y t)
    (pair : V * W = ∑ t, X t * Y t)
    (input : Vin * Win = ∑ t, X t ⊗ₖ Y t)
    (output : Vout * Wout = ∑ t, Y t ⊗ₖ X t)
    (delivered : Vout * (V ⊗ₖ V) * Vin = -(Wout * (V ⊗ₖ V) * Win)) :
    (V * W) * (V * W) = -1 := by
  have h := (delivery_iff_transport _ hvout hwin).mp delivered
  have twice : (V ⊗ₖ V) * (V ⊗ₖ V) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hv, Matrix.one_kronecker_one]
  apply phase_square hv hw
  rw [pair]
  apply crossing_fixed X Y V hv locality
  rw [← input, ← output, ← h, mul_assoc, twice, mul_one]

end

end Distinctions.Observer.WitnessAccess.Resident
