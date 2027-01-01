module

public import Distinctions.Physics.QubitTests
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! # Exact two-level readers, §23
The two positions induce opposite phases on an equal superposition of
Z eigenvectors. We certify optimal equal-prior discrimination against
every binary contraction, including the endpoints of the error interval.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum Real
open scoped ComplexOrder

def plusSpin : Qubit := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

def translation (θ : ℝ) : Qubit :=
  !![(⟨cos θ, -sin θ⟩ : ℂ), 0; 0, (⟨cos θ, sin θ⟩ : ℂ)]

def signTest (θ : ℝ) : Qubit :=
  !![0, (⟨sin θ, cos θ⟩ : ℂ); (⟨sin θ, -cos θ⟩ : ℂ), 0]

def outputSpin (θ : ℝ) : Qubit := translation θ * plusSpin * (translation θ)ᴴ

theorem plus_density : Density plusSpin := by
  constructor
  · have h : plusSpin = plusSpinᴴ * plusSpin := by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [plusSpin, mul_apply, Fin.sum_univ_two]
    rw [h]
    exact posSemidef_conjTranspose_mul_self _
  · norm_num [plusSpin, trace, Fin.sum_univ_two]

theorem translation_unitary (θ : ℝ) : (translation θ)ᴴ * translation θ = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [translation, mul_apply, Fin.sum_univ_two, one_apply] <;>
    nlinarith [sin_sq_add_cos_sq θ]

theorem output_density (θ : ℝ) : Density (outputSpin θ) := by
  refine ⟨plus_density.psd.mul_mul_conjTranspose_same _, ?_⟩
  rw [outputSpin, trace_mul_cycle, translation_unitary, one_mul, plus_density.normalized]

theorem sign_reflection (θ : ℝ) : Reflection (signTest θ) := by
  constructor
  · unfold IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [signTest]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [signTest, mul_apply, Fin.sum_univ_two, one_apply] <;>
      nlinarith [sin_sq_add_cos_sq θ]

theorem spin_difference (θ : ℝ) : plusSpin - outputSpin θ = sin θ • signTest θ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.vecMul, dotProduct, -Complex.ofReal_sin, outputSpin, plusSpin, translation, signTest, mul_apply, Fin.sum_univ_two,
      Complex.real_smul, Complex.div_ofNat_re, Complex.div_ofNat_im] <;>
    nlinarith [sin_sq_add_cos_sq θ]

theorem trace_product_nonneg {A B : Qubit} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ mean A B := by
  obtain ⟨C, rfl⟩ := posSemidef_iff_eq_transpose_mul_self.mp ha
  rw [mean, Matrix.mul_assoc, trace_mul_comm]
  exact trace_re_nonneg (hb.mul_mul_conjTranspose_same C)

theorem reflection_dual {A B : Qubit} (ha : Reflection A) (hb : Binary B) :
    mean A B ≤ 2 := by
  have h1 := trace_product_nonneg (reflection_binary ha).plus hb.minus
  have h2 := trace_product_nonneg (reflection_binary ha).minus hb.plus
  simp only [mean, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, trace_add,
    trace_sub, trace_one, Complex.add_re, Complex.sub_re, Complex.natCast_re, Fintype.card_fin] at h1 h2
  unfold mean
  norm_num at h1 h2
  linarith

/-- Signed decision bias for two equally likely inputs. Dividing the
difference of ±1 expectations by two gives 1 − 2 times error. -/
def spinBias (θ : ℝ) (A : Qubit) := (mean plusSpin A - mean (outputSpin θ) A) / 2

theorem spin_bias_formula (θ : ℝ) (A : Qubit) :
    spinBias θ A = sin θ * mean (signTest θ) A / 2 := by
  have h : mean plusSpin A - mean (outputSpin θ) A = mean (plusSpin - outputSpin θ) A := by
    simp only [mean, sub_mul, trace_sub, Complex.sub_re]
  rw [spinBias, h, spin_difference]
  simp only [mean, smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul]

theorem spin_optimal {ε : ℝ} (hl : 0 ≤ ε) (hu : ε ≤ 1 / 2) :
    IsGreatest {s | ∃ A : Qubit, Binary A ∧ spinBias (arcsin (1 - 2 * ε)) A = s}
      (1 - 2 * ε) := by
  let θ := arcsin (1 - 2 * ε)
  have hs : sin θ = 1 - 2 * ε := sin_arcsin (by linarith) (by linarith)
  have ht := sign_reflection θ
  constructor
  · refine ⟨signTest θ, reflection_binary ht, ?_⟩
    have he : mean (signTest θ) (signTest θ) = 2 := by
      rw [mean, ht.sq, trace_one]
      norm_num
    rw [spin_bias_formula, hs, he]
    ring
  · rintro _ ⟨A, ha, rfl⟩
    rw [spin_bias_formula, hs]
    change (1 - 2 * ε) * mean (signTest θ) A / 2 ≤ 1 - 2 * ε
    nlinarith [mul_le_mul_of_nonneg_left (reflection_dual ht ha) (by linarith : 0 ≤ 1 - 2 * ε)]

def spinGenerator (hbar d θ : ℝ) := (hbar * θ / d) • Z

theorem spin_generator_centered (hbar d θ : ℝ) : mean plusSpin (spinGenerator hbar d θ) = 0 := by
  rw [spinGenerator, mean_smul]
  have h : mean plusSpin Z = 0 := by
    norm_num [mean, plusSpin, Z, trace, mul_fin_two, Fin.sum_univ_two]
  rw [h, mul_zero]

/-- In the generator's eigenbasis the impulse multiplies each basis
vector by exp(−i d λ / ℏ). -/
theorem spin_phase {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d) (θ : ℝ) :
    translation θ = diagonal fun i =>
      Complex.exp (↑(-d * (spinGenerator hbar d θ i i).re / hbar) * Complex.I) := by
  have h0 : -d * (spinGenerator hbar d θ 0 0).re / hbar = -θ := by
    simp only [spinGenerator, Z, smul_apply, of_apply, cons_val_zero, Complex.smul_re,
      Complex.one_re, smul_eq_mul, mul_one]
    field_simp
    ring
  have h1 : -d * (spinGenerator hbar d θ 1 1).re / hbar = θ := by
    simp [spinGenerator, Z, Complex.smul_re]
    field_simp
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [translation, of_apply, diagonal_apply, Fin.zero_eta, Fin.mk_one, h0, h1] <;>
    apply Complex.ext <;> simp [-Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h0, h1]

end Distinctions.Physics
