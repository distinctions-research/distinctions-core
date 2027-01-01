module

public import Distinctions.Physics.Sharp
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! # Independent systems in the finite model
The tensor product uses pairs of indices. We verify the local measurement
rule for the partial trace and the disjoint-fragment premise in §18.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped ComplexOrder Kronecker

variable {ι κ μ : Type}

theorem adjoint_tensor (A : Op ι) (B : Op κ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext i j
  simp [mul_comm]

theorem tensor_sub_left (A A' : Op ι) (B : Op κ) : (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext i j
  simp [sub_mul]

theorem tensor_sub_right (A : Op ι) (B B' : Op κ) : A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext i j
  simp [mul_sub]

variable [Fintype ι] [Fintype κ]

theorem psd_tensor {A : Op ι} {B : Op κ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  obtain ⟨C, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp ha
  obtain ⟨D, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp hb
  rw [mul_kronecker_mul, ← adjoint_tensor]
  exact posSemidef_conjTranspose_mul_self _

theorem density_tensor {ρ : Op ι} {σ : Op κ} (hr : Density ρ) (hs : Density σ) :
    Density (ρ ⊗ₖ σ) :=
  ⟨psd_tensor hr.psd hs.psd, by rw [trace_kronecker, hr.normalized, hs.normalized, one_mul]⟩

variable [DecidableEq κ]

/-- Tracing out a register preserves the expectation of a measurement on the other. -/
theorem local_mean (ρ : Op (ι × κ)) (A : Op ι) :
    mean (partialTrace ρ) A = mean ρ (A ⊗ₖ (1 : Op κ)) := by
  unfold mean
  congr 1
  simp [trace, mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [DecidableEq ι]

theorem binary_left {A : Op ι} (ha : Binary A) : Binary (A ⊗ₖ (1 : Op κ)) := by
  constructor
  · simpa only [add_kronecker, one_kronecker_one] using
      psd_tensor ha.plus (PosSemidef.one (n := κ) (R := ℂ))
  · simpa only [tensor_sub_left, one_kronecker_one] using
      psd_tensor ha.minus (PosSemidef.one (n := κ) (R := ℂ))

theorem binary_right {B : Op κ} (hb : Binary B) : Binary ((1 : Op ι) ⊗ₖ B) := by
  constructor
  · simpa only [kronecker_add, one_kronecker_one] using
      psd_tensor (PosSemidef.one (n := ι) (R := ℂ)) hb.plus
  · simpa only [tensor_sub_right, one_kronecker_one] using
      psd_tensor (PosSemidef.one (n := ι) (R := ℂ)) hb.minus

theorem reflection_tensor {A : Op ι} {B : Op κ} (ha : Reflection A) (hb : Reflection B) :
    Reflection (A ⊗ₖ B) := by
  constructor
  · rw [IsHermitian, adjoint_tensor, ha.hermitian.eq, hb.hermitian.eq]
  · rw [← mul_kronecker_mul, ha.sq, hb.sq, one_kronecker_one]

theorem identity_reflection : Reflection (1 : Op ι) := ⟨isHermitian_one, one_mul _⟩

/-- The arbitrary local sign tests on F and E are independent. In particular
they can both be optimizers, whenever these are chosen projectively. -/
theorem fragment_complementarity [Fintype μ] [DecidableEq μ]
    {ρ : Op (ι × κ × μ)} {N M : Op ι} {F : Op κ} {E : Op μ}
    (hρ : Density ρ) (hn : Reflection N) (hm : Reflection M) (hperp : N * M = -(M * N))
    (hf : Reflection F) (he : Reflection E) :
    mean ρ (N ⊗ₖ (F ⊗ₖ (1 : Op μ))) ^ 2 +
      mean ρ (M ⊗ₖ ((1 : Op κ) ⊗ₖ E)) ^ 2 ≤ 1 := by
  refine complementarity hρ (reflection_tensor hn (reflection_tensor hf identity_reflection))
    (reflection_tensor hm (reflection_tensor identity_reflection he)) ?_
  simp only [← mul_kronecker_mul, one_mul, mul_one, hperp]
  ext i j
  simp

end Distinctions.Physics
