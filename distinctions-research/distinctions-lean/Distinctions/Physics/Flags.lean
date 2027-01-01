module

public import Distinctions.Physics.Correlated

@[expose] public section

/-! # A purification of the §16 counterexample
The first flag records the X operation and the second the Z operation.
The fragment is in the Hadamard basis. Replacing Y by XZ changes only a
flag phase and allows a real amplitude certificate.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

def flagAmp (a b : ℝ) (i k : Pair) : ℝ :=
  (if k = (0, 0) then a else b) * (if i.1 = 1 ∧ k.2 = 1 then -1 else 1) *
    (if i.1 ≠ k.1 ∧ i.2 = 1 then -1 else 1) / 2

def flagged (a b : ℝ) : Op (Pair × Pair) :=
  of fun i j => (↑(flagAmp a b i.1 i.2 * flagAmp a b j.1 j.2) : ℂ)

set_option maxHeartbeats 1600000 in
theorem flag_reduction {a b : ℝ} (ha : a ^ 2 = 31 / 40) (hb : b ^ 2 = 3 / 40) :
    partialTrace (flagged a b) = isotropic (7 / 10) := by
  have ha' : (a : ℂ) ^ 2 = 31 / 40 := by rw [← Complex.ofReal_pow, ha]; norm_num
  have hb' : (b : ℂ) ^ 2 = 3 / 40 := by rw [← Complex.ofReal_pow, hb]; norm_num
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [partialTrace_apply, Fintype.sum_prod_type, Fin.sum_univ_two, flagged, flagAmp,
      isotropic, signH, Complex.real_smul, one_apply] <;>
    ring_nf <;> rw [ha', hb'] <;> norm_num <;> decide

theorem flagged_density {a b : ℝ} (ha : a ^ 2 = 31 / 40) (hb : b ^ 2 = 3 / 40) :
    Density (flagged a b) := by
  constructor
  · let V : Matrix Unit (Pair × Pair) ℂ := of fun _ i => ↑(flagAmp a b i.1 i.2)
    have hf : flagged a b = Vᴴ * V := by
      ext i j
      simp [V, flagged, mul_apply]
    rw [hf]
    exact posSemidef_conjTranspose_mul_self _
  · rw [← trace_partialTrace, flag_reduction ha hb]
    exact (isotropic_density (by norm_num) (by norm_num)).normalized

set_option maxHeartbeats 2400000 in
theorem flag_mean (a b : ℝ) (E : Op Pair) :
    mean (flagged a b) ((Z ⊗ₖ (1 : Qubit)) ⊗ₖ E) =
      a * b * ((E (0, 0) (0, 1)).re + (E (0, 1) (0, 0)).re) +
      b ^ 2 * ((E (1, 0) (1, 1)).re + (E (1, 1) (1, 0)).re) := by
  simp [mean, trace, Fintype.sum_prod_type, Fin.sum_univ_two, flagged, flagAmp,
    mul_apply, Z, one_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem fragment_mean (t : ℝ) (B : Qubit) :
    mean (isotropic t) (Z ⊗ₖ B) = t * ((B 0 1).re + (B 1 0).re) / 2 := by
  simp [mean, trace, Fintype.sum_prod_type, Fin.sum_univ_two, isotropic, signH,
    mul_apply, Z, one_apply, Complex.real_smul, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

/-- A local coherence bound obtained by testing I ∓ A on eᵢ ± eⱼ. -/
theorem coherence_bound {ι : Type} [Fintype ι] [DecidableEq ι] {A : Op ι}
    (h : Binary A) {i j : ι} (hij : i ≠ j) :
    (A i j).re + (A j i).re ≤ 2 := by
  have hs (k : ι) : star (Pi.single k (1 : ℂ) : ι → ℂ) = Pi.single k (1 : ℂ) := by
    ext l
    simp [Pi.single_apply]
  have hm := h.minus.re_dotProduct_nonneg (Pi.single i 1 + Pi.single j 1)
  have hp := h.plus.re_dotProduct_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [star_add, star_sub, hs, add_dotProduct, sub_dotProduct, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, single_dotProduct, one_apply, hij, Ne.symm hij] at hm hp
  linarith

theorem fragment_optimal :
    IsGreatest {s | ∃ B : Qubit, Binary B ∧ mean (isotropic (7 / 10)) (Z ⊗ₖ B) = s} (7 / 10) := by
  constructor
  · refine ⟨X, reflection_binary X_reflection, ?_⟩
    rw [fragment_mean]
    norm_num [X]
  · rintro _ ⟨B, hb, rfl⟩
    rw [fragment_mean]
    linarith [coherence_bound hb (show (0 : Fin 2) ≠ 1 by decide)]

theorem flag_optimal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsGreatest {s | ∃ E : Op Pair, Binary E ∧
      mean (flagged a b) ((Z ⊗ₖ (1 : Qubit)) ⊗ₖ E) = s} (2 * a * b + 2 * b ^ 2) := by
  constructor
  · refine ⟨(1 : Qubit) ⊗ₖ X, binary_right (reflection_binary X_reflection), ?_⟩
    rw [flag_mean]
    simp [X, one_apply]
    ring
  · rintro _ ⟨E, he, rfl⟩
    rw [flag_mean]
    have h1 := coherence_bound he (show ((0, 0) : Pair) ≠ (0, 1) by decide)
    have h2 := coherence_bound he (show ((1, 0) : Pair) ≠ (1, 1) by decide)
    linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]

/-- The same pure state witnesses all three claims. Bias is optimized
over arbitrary binary tests on the indicated register. -/
theorem flag_counterexample :
    ∃ (ρ : Op (Pair × Pair)) (d : ℝ), Density ρ ∧
      IsGreatest {s | ∃ E : Op Pair, Binary E ∧
        mean ρ ((Z ⊗ₖ (1 : Qubit)) ⊗ₖ E) = s} d ∧
      IsGreatest {s | ∃ B : Qubit, Binary B ∧
        mean (partialTrace ρ) (Z ⊗ₖ B) = s} (7 / 10) ∧
      6321 / 10000 < d ∧ d < 6322 / 10000 ∧ d < 7 / 10 ∧
      IsGreatest (ScoreSet (partialTrace ρ)) 2 := by
  let a := Real.sqrt (31 / 40)
  let b := Real.sqrt (3 / 40)
  have ha : a ^ 2 = 31 / 40 := Real.sq_sqrt (by norm_num)
  have hb : b ^ 2 = 3 / 40 := Real.sq_sqrt (by norm_num)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hr : Real.sqrt ((1 + 3 * (7 / 10)) * (1 - 7 / 10)) = 4 * a * b := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), mul_pow, mul_pow, ha, hb]
    norm_num
  have he : 2 * a * b + 2 * b ^ 2 = flagDistance (7 / 10) := by
    rw [flagDistance, hr, hb]
    ring
  refine ⟨flagged a b, flagDistance (7 / 10), flagged_density ha hb, ?_, ?_⟩
  · rw [← he]
    exact flag_optimal ha0 hb0
  · rw [flag_reduction ha hb]
    exact ⟨fragment_optimal, correlated_certificate⟩

end Distinctions.Physics
