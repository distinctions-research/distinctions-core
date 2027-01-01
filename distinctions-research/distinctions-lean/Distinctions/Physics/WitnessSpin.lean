module

public import Distinctions.Physics.WitnessAxes

@[expose] public section

/-!
# A direct witness bound for spin measurements
In the two CHSH rows (A+A')B and (A-A')B', insert complementary pieces of
the witness W E. The two cross terms vanish separately. The resulting
sum of second moments is bounded by 4α² + β² for arbitrary weights α, β.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Second-moment contraction in a subsystem, without a product-state hypothesis. -/
theorem weighted_second_moment {ρ : Op (ι × κ)} {S : Op ι} {B : Op κ}
    (hρ : Density ρ) (hs : S.IsHermitian) (hb : Binary B) :
    mean ρ ((S ⊗ₖ B) * (S ⊗ₖ B)) ≤ mean ρ ((S * S) ⊗ₖ (1 : Op κ)) := by
  have hss : (S * S).PosSemidef := by
    simpa only [hs.eq] using posSemidef_conjTranspose_mul_self S
  have hm := hρ.nonneg (psd_tensor hss (hb.plus.conjTranspose_mul_mul_same (1 - B)))
  have hp := hρ.nonneg (psd_tensor hss (hb.minus.conjTranspose_mul_mul_same (1 + B)))
  rw [hb.minus.isHermitian.eq] at hm
  rw [hb.plus.isHermitian.eq] at hp
  rw [← mul_kronecker_mul]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, tensor_sub_right,
    kronecker_add, mean_add, mean_sub] at hm hp
  linarith

variable [DecidableEq ι]

/-- The norm estimate per row uses only commutation of the two responses. -/
theorem witness_row {ρ : Op (ι × κ)} {S V : Op ι} {B E : Op κ}
    (hρ : Density ρ) (hs : S.IsHermitian) (hv : V.IsHermitian) (hb : Binary B) (he : Binary E)
    (hsv : S * V + V * S = 0) (hbe : B * E = E * B) (a b : ℝ) :
    (a * mean ρ (S ⊗ₖ B) + b * mean ρ (V ⊗ₖ E)) ^ 2 ≤
      a ^ 2 * mean ρ ((S * S) ⊗ₖ (1 : Op κ)) + b ^ 2 * mean ρ ((V * V) ⊗ₖ (1 : Op κ)) := by
  let X := S ⊗ₖ B
  let Y := V ⊗ₖ E
  have hh : (a • X + b • Y).IsHermitian := by
    simp [IsHermitian, X, Y, adjoint_tensor, hs.eq, hv.eq, hb.hermitian.eq, he.hermitian.eq]
  have hc : X * Y + Y * X = 0 := by
    simp only [X, Y, ← mul_kronecker_mul, hbe, ← add_kronecker, hsv, zero_kronecker]
  have hcross : b • (a • (X * Y)) + a • (b • (Y * X)) = 0 := by
    rw [smul_comm b a, ← smul_add, ← smul_add, hc, smul_zero, smul_zero]
  have hexp : (a • X + b • Y) * (a • X + b • Y) =
      a • (a • (X * X)) + b • (b • (Y * Y)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    rw [← add_assoc, add_assoc (a • a • (X * X)), add_comm (a • b • (Y * X)), hcross, add_zero]
  have h := mean_sq_le hρ hh
  rw [hexp] at h
  simp only [mean_add, mean_smul, X, Y] at h
  linarith only [h, mul_le_mul_of_nonneg_left (weighted_second_moment hρ hs hb) (sq_nonneg a),
    mul_le_mul_of_nonneg_left (weighted_second_moment hρ hv he) (sq_nonneg b)]

/-- A sharp ellipse follows from the family of linear bounds by taking
the normal parallel to the scaled point (s, 2q). -/
private theorem ellipse {s q : ℝ}
    (h : ∀ a b : ℝ, (a * s + b * q) ^ 2 ≤ 2 * (4 * a ^ 2 + b ^ 2)) :
    s ^ 2 + 4 * q ^ 2 ≤ 8 := by
  nlinarith only [h s (4 * q), sq_nonneg (s ^ 2 + 4 * q ^ 2 - 8)]

/-- The external-witness inequality, in the commuting-response model.
The source settings and witness axis are traceless reflections. Only B
and B' need to be compatible with E, not with each other. -/
theorem spin_witness {ρ : Op (Fin 2 × κ)} {A A' W : Qubit} {B B' E : Op κ}
    (hρ : Density ρ) (ha : Reflection A) (ha' : Reflection A') (hw : Reflection W)
    (ha0 : A.trace = 0) (ha0' : A'.trace = 0) (hw0 : W.trace = 0)
    (hb : Binary B) (hb' : Binary B') (he : Binary E)
    (hbe : B * E = E * B) (hbe' : B' * E = E * B') :
    mean ρ (bell A A' B B') ^ 2 + 4 * mean ρ (W ⊗ₖ E) ^ 2 ≤ 8 := by
  have hst : (A + A') * (A - A') + (A - A') * (A + A') = 0 := by
    simp only [add_mul, sub_mul, mul_add, mul_sub, ha.sq, ha'.sq]
    abel
  obtain ⟨U, V, hu, hv, huv, hsv, htu, hperp⟩ := split_axis
    (ha.hermitian.add ha'.hermitian) hw.hermitian
    (by rw [trace_add, ha0, ha0', add_zero]) hw0 hst
  have hww : U * U + V * V = 1 := by
    have h := hw.sq
    rw [← huv, add_mul, mul_add, mul_add] at h
    rw [← add_assoc, add_assoc (U * U), hperp, add_zero] at h
    exact h
  have htotal : mean ρ ((U * U) ⊗ₖ (1 : Op κ)) + mean ρ ((V * V) ⊗ₖ (1 : Op κ)) = 1 := by
    rw [← mean_add, ← add_kronecker, hww, one_kronecker_one, hρ.mean_one]
  apply ellipse
  intro a b
  have h1 := witness_row hρ (ha.hermitian.add ha'.hermitian) hv hb he hsv hbe a b
  have h2 := witness_row hρ (ha.hermitian.sub ha'.hermitian) hu hb' he htu hbe' a b
  have ht := congrArg (fun x : ℝ => b ^ 2 * x) htotal
  have hdiff := sq_nonneg ((a * mean ρ ((A + A') ⊗ₖ B) + b * mean ρ (V ⊗ₖ E)) -
    (a * mean ρ ((A - A') ⊗ₖ B') + b * mean ρ (U ⊗ₖ E)))
  rw [← huv]
  simp only [bell, add_mul, mul_add, sub_mul, mul_sub, ha.sq, ha'.sq, tensor_sub_left,
    add_kronecker, one_kronecker_one, hρ.mean_one, mean_add, mean_sub] at h1 h2 hdiff ⊢
  linear_combination 2 * h1 + 2 * h2 + 2 * ht + hdiff

end Distinctions.Physics
