module

public import Distinctions.Core.FiniteMatrixQuantum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Sharp marginals and complementarity
The Physics of a Record, §18. The first argument starts from the four
pulled-back joint effects. The second starts from the two signed product
observables on the global system.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {ι : Type} [Fintype ι]

/-- If `0 ≤ M ≤ P` in the positive semidefinite order, M kills the kernel of P. -/
theorem kernel_inclusion {P M : Op ι} (hM : M.PosSemidef) (hle : (P - M).PosSemidef)
    (x : ι → ℂ) (hx : P *ᵥ x = 0) : M *ᵥ x = 0 := by
  apply (hM.dotProduct_mulVec_zero_iff x).mp
  have h := hle.2 x
  rw [sub_mulVec, hx, dotProduct_sub, dotProduct_zero, sub_nonneg] at h
  exact le_antisymm h (hM.2 x)

/-- An effect dominated by an orthogonal projection is supported on that projection. -/
theorem supported {P M : Op ι} (hp : P.IsHermitian) (hsq : P * P = P)
    (hM : M.PosSemidef) (hle : (P - M).PosSemidef) : P * M = M ∧ M * P = M := by
  classical
  have h : M * P = M := by
    have hvec (x : ι → ℂ) : (M * P) *ᵥ x = M *ᵥ x := by
      have hz : P *ᵥ (x - P *ᵥ x) = 0 := by
        rw [mulVec_sub, mulVec_mulVec, hsq, sub_self]
      have hm := kernel_inclusion hM hle _ hz
      rw [mulVec_sub, mulVec_mulVec, sub_eq_zero] at hm
      exact hm.symm
    exact ext_of_mulVec_single fun _ => hvec _
  refine ⟨?_, h⟩
  simpa only [conjTranspose_mul, hp.eq, hM.isHermitian.eq] using
    congrArg Matrix.conjTranspose h

variable [DecidableEq ι]

/-- A sharp first marginal commutes with the second. Sharpness of Q is unnecessary. -/
theorem sharp_broadcasting {P Q M₀₀ M₀₁ M₁₀ M₁₁ : Op ι}
    (hP : P.IsHermitian) (hPP : P * P = P)
    (h00 : M₀₀.PosSemidef) (h01 : M₀₁.PosSemidef)
    (h10 : M₁₀.PosSemidef) (h11 : M₁₁.PosSemidef)
    (h0 : M₀₀ + M₀₁ = 1 - P) (h1 : M₁₀ + M₁₁ = P) (hq : M₀₁ + M₁₁ = Q) :
    P * Q = M₁₁ ∧ Q * P = M₁₁ := by
  have h11' := supported hP hPP h11 (by rw [← h1, add_sub_cancel_right]; exact h10)
  have h01' := supported (isHermitian_one.sub hP)
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]) h01
    (by rw [← h0, add_sub_cancel_right]; exact h00)
  rw [sub_mul, one_mul, sub_eq_self] at h01'
  rw [mul_sub, mul_one, sub_eq_self] at h01'
  rw [← hq, mul_add, add_mul, h11'.1, h11'.2, h01'.1, h01'.2, zero_add]
  exact ⟨rfl, rfl⟩

/-- Variance as the expectation of a square, with no pure-state restriction. -/
theorem mean_sq_le {ρ A : Op ι} (hρ : Density ρ) (hA : A.IsHermitian) :
    mean ρ A ^ 2 ≤ mean ρ (A * A) := by
  have h1 : (mean ρ A • (1 : Op ι)).IsHermitian := by
    simp [IsHermitian]
  have h := hρ.square_nonneg (hA.sub h1)
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    mean_sub, mean_smul, hρ.mean_one] at h
  nlinarith

/-- Orthogonal spin predictions against disjoint projective responses give
anticommuting reflections A and B. Their squared biases fit inside the unit disk. -/
theorem complementarity {ρ A B : Op ι} (hρ : Density ρ)
    (ha : Reflection A) (hb : Reflection B) (hab : A * B = -(B * A)) :
    mean ρ A ^ 2 + mean ρ B ^ 2 ≤ 1 := by
  let a := mean ρ A
  let b := mean ρ B
  have hh : (a • A + b • B).IsHermitian := by
    simp [IsHermitian, ha.hermitian.eq, hb.hermitian.eq]
  have h := mean_sq_le hρ hh
  have hcancel : b • (a • (A * B)) = -(a • (b • (B * A))) := by
    rw [hab, smul_neg, smul_neg, smul_comm]
  have hs : (a • A + b • B) * (a • A + b • B) =
      a • (a • (1 : Op ι)) + b • (b • (1 : Op ι)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, ha.sq, hb.sq, hcancel]
    abel
  rw [hs] at h
  simp only [mean_add, mean_smul, hρ.mean_one, mul_one, a, b] at h
  nlinarith [sq_nonneg (mean ρ A ^ 2 + mean ρ B ^ 2 - 1)]

end Distinctions.Physics
