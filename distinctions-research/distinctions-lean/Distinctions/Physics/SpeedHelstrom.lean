module

public import Distinctions.Physics.SpeedLocal
public import Distinctions.Physics.QubitTests
public import Distinctions.Physics.Tensor

@[expose] public section

/-!
# Finite Helstrom discrimination and trace-distance speed

Using the signs of the eigenvalues constructs an optimal projective test,
including when the states have coincident eigenvalues. The optimization
is over every binary observable. This gives the trace-distance formulation
of the speed limit and its restriction to a factor by partial trace.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum Real
open scoped ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Trace norm of a Hermitian matrix, expressed via the real spectrum. -/
def spectralL1 {H : Op ι} (h : H.IsHermitian) := ∑ i, |h.eigenvalues i|

/-- Variational formula with explicit attainment by a reflection. -/
theorem spectral_optimum {H : Op ι} (h : H.IsHermitian) :
    (∃ A : Op ι, Reflection A ∧ mean H A = spectralL1 h) ∧
    ∀ A : Op ι, Binary A → mean H A ≤ spectralL1 h := by
  let U : Op ι := h.eigenvectorUnitary
  let d := h.eigenvalues
  let D : Op ι := diagonal fun i => (d i : ℂ)
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.2.1
  have hu' : U * Uᴴ = 1 := h.eigenvectorUnitary.2.2
  have hcalc (A : Op ι) : mean H A = ∑ i, d i * ((Uᴴ * A * U) i i).re := by
    have h1 : H = U * D * Uᴴ := h.spectral_theorem
    have h2 : (H * A).trace = (D * (Uᴴ * A * U)).trace := by
      rw [h1, Matrix.mul_assoc U D Uᴴ, Matrix.mul_assoc, trace_mul_comm U]
      simp only [Matrix.mul_assoc]
    rw [mean, h2]
    simp only [D, trace, Complex.re_sum, diag_apply, diagonal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  constructor
  · let s (i : ι) : ℂ := if 0 ≤ d i then 1 else -1
    let S : Op ι := diagonal s
    have hs : S.IsHermitian := by
      rw [IsHermitian, show S = diagonal s from rfl, diagonal_conjTranspose]
      apply congrArg diagonal
      funext i
      simp only [Pi.star_apply, s]
      split <;> simp
    have hsq : S * S = 1 := by
      unfold S
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := ι) (α := ℂ) using 2
      funext i
      unfold s
      split <;> simp
    refine ⟨U * S * Uᴴ, ⟨isHermitian_mul_mul_conjTranspose U hs, ?_⟩, ?_⟩
    · calc
        _ = U * S * (Uᴴ * U) * S * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hu, mul_one, Matrix.mul_assoc U S S, hsq, mul_one, hu']
    · rw [hcalc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, one_mul,
        Matrix.mul_assoc S, hu, mul_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      change d i * (diagonal s i i).re = |d i|
      rw [diagonal_apply_eq]
      unfold s
      split
      · rename_i hi; simp [abs_of_nonneg hi]
      · rename_i hi; simp [abs_of_neg (lt_of_not_ge hi)]
  · intro A ha
    have hm := ha.minus.conjTranspose_mul_mul_same U
    have hp := ha.plus.conjTranspose_mul_mul_same U
    rw [mul_sub, sub_mul, mul_one, hu] at hm
    rw [mul_add, add_mul, mul_one, hu] at hp
    rw [hcalc]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := diagonal_bound hp i
    have h2 := diagonal_bound hm i
    simp at h1 h2
    change d i * ((Uᴴ * A * U) i i).re ≤ |d i|
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)


variable {ρ σ : Op ι}

/-- Trace distance, one half the trace norm of the difference. -/
def traceDistance (hr : Density ρ) (hs : Density σ) : ℝ :=
  spectralL1 (hr.psd.isHermitian.sub hs.psd.isHermitian) / 2

/-- The Helstrom observable exists and can be chosen projective. -/
theorem trace_test (hr : Density ρ) (hs : Density σ) :
    ∃ A : Op ι, Reflection A ∧
      (mean ρ A - mean σ A) / 2 = traceDistance hr hs := by
  obtain ⟨A, ha, h⟩ := (spectral_optimum (hr.psd.isHermitian.sub hs.psd.isHermitian)).1
  simp only [mean, sub_mul, trace_sub, Complex.sub_re] at h
  exact ⟨A, ha, congrArg (· / 2) h⟩

theorem trace_bound (hr : Density ρ) (hs : Density σ) {A : Op ι} (ha : Binary A) :
    (mean ρ A - mean σ A) / 2 ≤ traceDistance hr hs := by
  have h := (spectral_optimum (hr.psd.isHermitian.sub hs.psd.isHermitian)).2 A ha
  simp only [mean, sub_mul, trace_sub, Complex.sub_re] at h
  exact div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)

theorem trace_range (hr : Density ρ) (hs : Density σ) :
    traceDistance hr hs ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨A, ha, h⟩ := trace_test hr hs
  constructor
  · unfold traceDistance spectralL1
    positivity
  · rw [← h]
    have h1 := binary_mean_abs hr (reflection_binary ha)
    have h2 := binary_mean_abs hs (reflection_binary ha)
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

/-- Minimum equal-prior decision error over all binary measurements. -/
theorem helstrom (hr : Density ρ) (hs : Density σ) :
    IsLeast {e | ∃ A : Op ι, Binary A ∧ decisionError ρ σ A = e}
      ((1 - traceDistance hr hs) / 2) := by
  constructor
  · obtain ⟨A, ha, h⟩ := trace_test hr hs
    refine ⟨A, reflection_binary ha, ?_⟩
    rw [decisionError, ← h]
    ring
  · rintro _ ⟨A, ha, rfl⟩
    unfold decisionError
    linarith only [trace_bound hr hs ha]

/-- Discarding a subsystem cannot increase distinguishability. -/
theorem trace_contraction {ρ σ : Op (ι × κ)} (hr : Density ρ) (hs : Density σ) :
    traceDistance hr.partialTrace hs.partialTrace ≤ traceDistance hr hs := by
  obtain ⟨A, ha, h⟩ := trace_test hr.partialTrace hs.partialTrace
  rw [← h, local_mean, local_mean]
  exact trace_bound hr hs (binary_left (reflection_binary ha))

/-- The speed bound for the full trace distance, for arbitrary mixed states. -/
theorem trace_speed_limit {G : Op ι} (hr : Density ρ) (hg : G.IsHermitian) (s t : ℝ) :
    arcsin (traceDistance (evolveState_density hg hr s) (evolveState_density hg hr t)) ≤
      |t - s| * Real.sqrt (variance ρ G) := by
  obtain ⟨A, ha, h⟩ := trace_test (evolveState_density hg hr s) (evolveState_density hg hr t)
  rw [← h]
  exact (arcsin_le_arcsin (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num))).trans
    (quantum_speed_limit hr hg (reflection_binary ha) s t)

end Distinctions.Physics
