module

public import Distinctions.Physics.CHSH

@[expose] public section

/-! # Reducing arbitrary binary qubit tests to constants and spin tests

Diagonalize A in its own eigenbasis. Its two eigenvalues lie in [-1,1],
so the coefficients of I and the conjugated Z have absolute sum at most one.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem negative_reflection {A : Op ι} (h : Reflection A) : Reflection (-A) := by
  exact ⟨h.hermitian.neg, by rw [neg_mul_neg, h.sq]⟩

theorem reflection_binary {A : Op ι} (h : Reflection A) : Binary A := by
  have half {M : Op ι} (hh : M.IsHermitian) (hs : M * M = M + M) : M.PosSemidef := by
    have h2 := posSemidef_conjTranspose_mul_self M
    rw [hh.eq, hs] at h2
    refine ⟨hh, fun x => ?_⟩
    have hx := h2.2 x
    rw [add_mulVec, dotProduct_add] at hx
    rw [Complex.nonneg_iff, Complex.add_re, Complex.add_im] at hx
    rw [Complex.nonneg_iff]
    constructor <;> linarith
  constructor
  · apply half (isHermitian_one.add h.hermitian)
    rw [add_mul, one_mul, mul_add, mul_one, h.sq, add_comm A]
  · apply half (isHermitian_one.sub h.hermitian)
    rw [sub_mul, one_mul, mul_sub, mul_one, h.sq]
    abel

theorem diagonal_bound {A : Op ι} (ha : A.PosSemidef) (i : ι) : 0 ≤ (A i i).re := by
  simpa [dotProduct, Pi.single_apply] using ha.re_dotProduct_nonneg (Pi.single i 1)

/-- A closed-form convex decomposition covering even a repeated eigenvalue. -/
theorem qubit_binary_decomposition {A : Qubit} (ha : Binary A) :
    ∃ (Q : Qubit) (x y : ℝ), Reflection Q ∧ Q.trace = 0 ∧
      |x| + |y| ≤ 1 ∧ A = x • (1 : Qubit) + y • Q := by
  let U : Qubit := ha.hermitian.eigenvectorUnitary
  let d := ha.hermitian.eigenvalues
  let D : Qubit := diagonal (fun i => (d i : ℂ))
  have hu : Uᴴ * U = 1 := ha.hermitian.eigenvectorUnitary.2.1
  have hu' : U * Uᴴ = 1 := ha.hermitian.eigenvectorUnitary.2.2
  have hd : Uᴴ * A * U = D := ha.hermitian.star_mul_self_mul_eq_diagonal
  have hm := ha.minus.conjTranspose_mul_mul_same U
  have hp := ha.plus.conjTranspose_mul_mul_same U
  rw [mul_sub, sub_mul, mul_one, hu, hd] at hm
  rw [mul_add, add_mul, mul_one, hu, hd] at hp
  have hb (i : Fin 2) : -1 ≤ d i ∧ d i ≤ 1 := by
    have h1 := diagonal_bound hp i
    have h2 := diagonal_bound hm i
    simp [D] at h1 h2
    constructor <;> linarith
  let x := (d 0 + d 1) / 2
  let y := (d 0 - d 1) / 2
  refine ⟨U * Z * Uᴴ, x, y, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact isHermitian_mul_mul_conjTranspose U Z_reflection.hermitian
  · calc
      _ = U * Z * (Uᴴ * U) * Z * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu, mul_one, Matrix.mul_assoc U Z Z, Z_reflection.sq, mul_one, hu']
  · rw [trace_mul_cycle, hu, one_mul]
    simp [Z, trace, Fin.sum_univ_two]
  · dsimp [x, y]
    rcases hb 0 with ⟨l0, u0⟩
    rcases hb 1 with ⟨l1, u1⟩
    rw [abs_eq_max_neg, abs_eq_max_neg, max_add, max_le_iff]
    simp only [add_max, max_le_iff]
    constructor <;> constructor <;> linarith
  · have hf : D = x • (1 : Qubit) + y • Z := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [x, y, D, Z, Complex.real_smul, diagonal_apply, one_apply] <;> ring
    calc
      A = U * D * Uᴴ := ha.hermitian.spectral_theorem
      _ = _ := by rw [hf, mul_add, add_mul, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, mul_one, hu']

end Distinctions.Physics
