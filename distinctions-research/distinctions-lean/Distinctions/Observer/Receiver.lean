module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Coherent reception with two normalized block columns

The receiver acts on the right. With the column normalization ∑ Bⱼᴴ Bⱼ = 1,
the accepted output uses Bⱼ, while the projection back into the original blocks
uses Bⱼᴴ. The residual Gram matrix gives both the scalar loss and the change in
the first marginal. All index sets are finite and the input may be rectangular.
-/

noncomputable section

namespace Distinctions.Observer.Receiver

open Matrix Finset

variable {d r ι : Type*} [Fintype d] [Fintype r] [Fintype ι]

/-- Squared Frobenius norm, with no division by the matrix size. -/
def weight (X : Matrix d r ℂ) : ℝ := (X * Xᴴ).trace.re

theorem weight_entries (X : Matrix d r ℂ) :
    weight X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  simp only [weight, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem weight_nonneg (X : Matrix d r ℂ) : 0 ≤ weight X := by
  rw [weight_entries]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem weight_eq_zero {X : Matrix d r ℂ} : weight X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [weight_entries] at h
    have hr := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp h
    ext i j
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun _ _ => Complex.normSq_nonneg _)).mp (hr i (mem_univ _)) j (mem_univ _))
  · rintro rfl
    simp [weight_entries]

omit [Fintype d] in
theorem phase_marginal (X : Matrix d r ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    (z • X) * (z • X)ᴴ = X * Xᴴ := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one, one_smul]

variable (A : ι → Matrix d d ℂ) (B : ι → Matrix r r ℂ)

/-- The accepted amplitude uses the receiver blocks without adjoints. -/
def K (X : Matrix d r ℂ) : Matrix d r ℂ := ∑ j, A j * X * B j

/-- The first marginal without postselection. -/
def emission (S : Matrix d d ℂ) : Matrix d d ℂ := ∑ j, A j * S * (A j)ᴴ

/-- The j-th block of the amplitude outside the accepted subspace. -/
def residual (X : Matrix d r ℂ) (j : ι) : Matrix d r ℂ :=
  A j * X - K A B X * (B j)ᴴ

theorem trace_emission [DecidableEq d] (hA : ∑ j, (A j)ᴴ * A j = 1)
    (S : Matrix d d ℂ) : (emission A S).trace = S.trace := by
  unfold emission
  rw [trace_sum]
  simp_rw [trace_mul_cycle _ S]
  rw [← trace_sum, ← Matrix.sum_mul, hA, Matrix.one_mul]

theorem residual_orthogonal [DecidableEq r] (hB : ∑ j, (B j)ᴴ * B j = 1)
    (X : Matrix d r ℂ) : ∑ j, residual A B X j * B j = 0 := by
  simp only [residual, Matrix.sub_mul, Matrix.mul_assoc (K A B X), sum_sub_distrib]
  rw [← Matrix.mul_sum, hB, Matrix.mul_one]
  exact sub_self _

/-- Matrix form of projection loss. Only the receiver normalization is needed. -/
theorem residual_gram [DecidableEq r] (hB : ∑ j, (B j)ᴴ * B j = 1)
    (X : Matrix d r ℂ) :
    ∑ j, residual A B X j * (residual A B X j)ᴴ =
      emission A (X * Xᴴ) - K A B X * (K A B X)ᴴ := by
  calc
    _ = (∑ j, residual A B X j * (A j * X)ᴴ) -
        (∑ j, residual A B X j * B j) * (K A B X)ᴴ := by
      rw [Matrix.sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [residual, conjTranspose_sub, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.mul_assoc]
    _ = _ := by
      rw [residual_orthogonal A B hB, Matrix.zero_mul, sub_zero]
      have hk : (K A B X)ᴴ = ∑ j, (A j * X * B j)ᴴ := conjTranspose_sum _ _
      rw [hk, Matrix.mul_sum, emission, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [residual, Matrix.sub_mul, conjTranspose_mul, Matrix.mul_assoc]

variable [DecidableEq d] [DecidableEq r]
variable (hA : ∑ j, (A j)ᴴ * A j = 1) (hB : ∑ j, (B j)ᴴ * B j = 1)

include hA hB

/-- The full shortfall in accepted weight is a sum of squared block residuals. -/
theorem projection_loss (X : Matrix d r ℂ) :
    weight X - weight (K A B X) = ∑ j, weight (residual A B X j) := by
  have h := congrArg (fun M : Matrix d d ℂ => M.trace.re) (residual_gram A B hB X)
  simpa only [weight, trace_sum, Complex.re_sum, trace_sub, Complex.sub_re,
    trace_emission A hA] using h.symm

theorem contractive (X : Matrix d r ℂ) : weight (K A B X) ≤ weight X := by
  rw [← sub_nonneg, projection_loss A B hA hB]
  exact sum_nonneg fun _ _ => weight_nonneg _

/-- Equality in the norm bound forces the actual output back into every block. -/
theorem weight_preserved_iff (X : Matrix d r ℂ) :
    weight (K A B X) = weight X ↔ ∀ j, A j * X = K A B X * (B j)ᴴ := by
  rw [eq_comm, ← sub_eq_zero, projection_loss A B hA hB,
    sum_eq_zero_iff_of_nonneg (fun _ _ => weight_nonneg _)]
  simp only [weight_eq_zero, residual, sub_eq_zero, mem_univ, forall_true_left]

/-- A phase eigenmode determines the direction of each receiver adjoint. -/
theorem mode_blocks (X : Matrix d r ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hmode : K A B X = z • X) :
    ∀ j, A j * X = (z • X) * (B j)ᴴ := by
  have hw : weight (K A B X) = weight X := by
    rw [hmode, weight, phase_marginal X hz]
    rfl
  simpa only [hmode] using (weight_preserved_iff A B hA hB X).mp hw

/-- The emitted marginal of a persistent mode equals its original marginal. -/
theorem mode_stationary (X : Matrix d r ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hmode : K A B X = z • X) :
    emission A (X * Xᴴ) = X * Xᴴ := by
  have h := residual_gram A B hB X
  have hr (j : ι) : residual A B X j = 0 := by
    rw [residual, hmode, mode_blocks A B hA hB X hz hmode j, sub_self]
  rw [hmode, phase_marginal X hz] at h
  exact sub_eq_zero.mp (by simpa only [hr, Matrix.zero_mul, sum_const_zero] using h.symm)

/-- Taking the adjoint and undoing the unit phase gives the right action. -/
theorem mode_right (X : Matrix d r ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hmode : K A B X = z • X) (j : ι) :
    B j * Xᴴ = z • (Xᴴ * (A j)ᴴ) := by
  have h := congrArg (fun M : Matrix d r ℂ => z • Mᴴ)
    (mode_blocks A B hA hB X hz hmode j)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
    Matrix.mul_smul, smul_smul, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one, one_smul] using h.symm

omit [DecidableEq r] hB in
/-- Given the square factorization X = R W, a self-adjoint R with right
inverse T and a coisometry W, the receiver in the W frame is fixed. -/
theorem matched_receiver (C : ι → Matrix d d ℂ) (hC : ∑ j, (C j)ᴴ * C j = 1)
    (R T W : Matrix d d ℂ) (hR : Rᴴ = R) (hT : R * T = 1) (hW : W * Wᴴ = 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hmode : K A C (R * W) = z • (R * W)) (j : ι) :
    W * C j * Wᴴ = z • (R * (A j)ᴴ * T) := by
  have h := mode_right A C hA hC (R * W) hz hmode j
  rw [conjTranspose_mul, hR] at h
  calc
    _ = W * (C j * (Wᴴ * R)) * T := by
      simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
    _ = _ := by
      rw [h, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc W,
        ← Matrix.mul_assoc W, hW, Matrix.one_mul]

/-- An identity at every finite return, without invertibility or a limit. -/
theorem iterate_transport (X : Matrix d r ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (hmode : K A B X = z • X) (Y : Matrix d r ℂ) (N : ℕ) :
    (K A B)^[N] Y * Xᴴ = z ^ N • (emission A)^[N] (Y * Xᴴ) := by
  have step (M : Matrix d r ℂ) :
      K A B M * Xᴴ = z • emission A (M * Xᴴ) := by
    rw [K, Matrix.sum_mul, emission, Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_assoc, mode_right A B hA hB X hz hmode j, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (emission A),
      step, ih, pow_succ', emission, emission, ← smul_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [DecidableEq r] hB in
/-- Cancelling Xᴴ gives the explicit finite-iterate formula in the square case. -/
theorem matched_iterates (C : ι → Matrix d d ℂ) (hC : ∑ j, (C j)ᴴ * C j = 1)
    (R T W : Matrix d d ℂ) (hR : Rᴴ = R) (hT : R * T = 1) (hW : Wᴴ * W = 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hmode : K A C (R * W) = z • (R * W))
    (Z : Matrix d d ℂ) (N : ℕ) :
    (K A C)^[N] (Z * (R * W)) =
      z ^ N • ((emission A)^[N] (Z * ((R * W) * (R * W)ᴴ)) * T * W) := by
  have h := iterate_transport A C hA hC (R * W) hz hmode (Z * (R * W)) N
  rw [Matrix.mul_assoc Z] at h
  have hinv : (R * W)ᴴ * (T * W) = 1 := by
    rw [conjTranspose_mul, hR, Matrix.mul_assoc, ← Matrix.mul_assoc R, hT,
      Matrix.one_mul, hW]
  have hm := congrArg (fun M : Matrix d d ℂ => M * (T * W)) h
  simpa only [Matrix.mul_assoc, hinv, Matrix.mul_one, Matrix.smul_mul] using hm

omit hA hB

/-- Two blocks sending their respective input coordinates to the first output. -/
def testBlock (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i k => if i = 0 ∧ k = j then 1 else 0

/-- Regression test for the opposite convention. On the unnormalized identity
input the wrong right adjoint doubles squared weight, even though the emitter
and receiver use the same normalized block column. -/
theorem wrong_adjoint :
    (∑ j, (testBlock j)ᴴ * testBlock j = 1) ∧
    weight (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 ∧
    weight (∑ j, testBlock j * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (testBlock j)ᴴ) = 4 := by
  constructor
  · ext i k
    fin_cases i <;> fin_cases k <;>
      simp [testBlock, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, conjTranspose_apply]
  · norm_num [weight_entries, testBlock, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, conjTranspose_apply, Complex.normSq_apply]


end Distinctions.Observer.Receiver
