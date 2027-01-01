module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Finite matrix quantum mechanics

Use `Op (Fin d)` for one system, `Op (Fin a × Fin b)` for two. All order
conditions below use positive semidefinite differences, never entrywise order.
-/

noncomputable section

namespace Distinctions.FiniteMatrixQuantum

open Matrix
open scoped ComplexOrder

abbrev Op (ι : Type) := Matrix ι ι ℂ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Positive semidefinite and unit trace. -/
structure Density (ρ : Op ι) : Prop where
  psd : ρ.PosSemidef
  normalized : ρ.trace = 1

/-- The real expectation functional, also defined on non-Hermitian products. -/
def mean (ρ A : Op ι) : ℝ := (ρ * A).trace.re

/-- Complex Hilbert–Schmidt inner product, conjugate linear in its first argument. -/
def hilbertSchmidt (A B : Op ι) : ℂ := (Aᴴ * B).trace

theorem hilbertSchmidt_conj (A B : Op ι) :
    star (hilbertSchmidt A B) = hilbertSchmidt B A := by
  simp only [hilbertSchmidt, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

@[simp] theorem mean_add (ρ A B : Op ι) : mean ρ (A + B) = mean ρ A + mean ρ B := by
  simp [mean, mul_add]

@[simp] theorem mean_sub (ρ A B : Op ι) : mean ρ (A - B) = mean ρ A - mean ρ B := by
  simp [mean, mul_sub]

@[simp] theorem mean_smul (ρ A : Op ι) (r : ℝ) : mean ρ (r • A) = r * mean ρ A := by
  simp [mean, mul_smul_comm, Complex.smul_re]

theorem trace_re_nonneg {A : Op ι} (h : A.PosSemidef) : 0 ≤ A.trace.re := by
  classical
  rw [trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  simpa [dotProduct, Pi.single_apply] using h.re_dotProduct_nonneg (Pi.single i 1)

theorem Density.nonneg {ρ A : Op ι} (hρ : Density ρ) (hA : A.PosSemidef) :
    0 ≤ mean ρ A := by
  obtain ⟨B, hB⟩ := posSemidef_iff_eq_transpose_mul_self.mp hρ.psd
  rw [mean, hB, Matrix.mul_assoc, trace_mul_comm]
  exact trace_re_nonneg (hA.mul_mul_conjTranspose_same B)

/-- Second moments of Hermitian matrices are nonnegative in every state. -/
theorem Density.square_nonneg {ρ A : Op ι} (hρ : Density ρ) (hA : A.IsHermitian) :
    0 ≤ mean ρ (A * A) := by
  apply hρ.nonneg
  simpa only [hA.eq] using posSemidef_conjTranspose_mul_self A

/-- Trace out the second index by summing the diagonal blocks. -/
def partialTrace (ρ : Op (ι × κ)) : Op ι :=
  ∑ k : κ, ρ.submatrix (fun i => (i, k)) (fun j => (j, k))

omit [Fintype ι] in
@[simp] theorem partialTrace_apply (ρ : Op (ι × κ)) (i j : ι) :
    partialTrace ρ i j = ∑ k, ρ (i, k) (j, k) := by
  simp [partialTrace, Matrix.sum_apply]

@[simp] theorem trace_partialTrace (ρ : Op (ι × κ)) : (partialTrace ρ).trace = ρ.trace := by
  simp [trace, Fintype.sum_prod_type]

theorem Density.partialTrace {ρ : Op (ι × κ)} (h : Density ρ) :
    Density (partialTrace ρ) := by
  classical
  refine ⟨?_, by rw [trace_partialTrace, h.normalized]⟩
  unfold FiniteMatrixQuantum.partialTrace
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PosSemidef.zero]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact (h.psd.submatrix (fun i => (i, k))).add ih

variable [DecidableEq ι]

@[simp] theorem Density.mean_one {ρ : Op ι} (h : Density ρ) : mean ρ 1 = 1 := by
  simp [mean, h.normalized]

/-- A binary observable with outcomes labelled ±1, including nonprojective tests. -/
structure Binary (A : Op ι) : Prop where
  plus : (1 + A).PosSemidef
  minus : (1 - A).PosSemidef

theorem Binary.hermitian {A : Op ι} (h : Binary A) : A.IsHermitian := by
  simpa using h.plus.isHermitian.sub (isHermitian_one : (1 : Op ι).IsHermitian)

/-- Projective binary observable. -/
structure Reflection (A : Op ι) : Prop where
  hermitian : A.IsHermitian
  sq : A * A = 1

abbrev Qubit := Op (Fin 2)

def X : Qubit := !![0, 1; 1, 0]
def Y : Qubit := !![0, -Complex.I; Complex.I, 0]
def Z : Qubit := !![1, 0; 0, -1]

theorem X_reflection : Reflection X := by
  constructor
  · unfold IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  · simp [X, mul_fin_two, one_fin_two]

theorem Y_reflection : Reflection Y := by
  constructor
  · unfold IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  · simp [Y, mul_fin_two, one_fin_two]

theorem Z_reflection : Reflection Z := by
  constructor
  · unfold IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  · simp [Z, mul_fin_two, one_fin_two]

theorem XY : X * Y = Complex.I • Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Y, Z, mul_fin_two]

theorem YZ : Y * Z = Complex.I • X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Y, Z, mul_fin_two]

theorem ZX : Z * X = Complex.I • Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Y, Z, mul_fin_two]

theorem XZ_anticommute : X * Z = -(Z * X) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Z, mul_fin_two]

/-- §7. Reversing the two events changes the unitary but leaves the output state unchanged. -/
theorem XZ_same_channel (ρ : Qubit) :
    (X * Z) * ρ * (X * Z)ᴴ = (Z * X) * ρ * (Z * X)ᴴ := by
  simp only [XZ_anticommute, conjTranspose_neg, neg_mul, mul_neg, neg_neg]

end Distinctions.FiniteMatrixQuantum
