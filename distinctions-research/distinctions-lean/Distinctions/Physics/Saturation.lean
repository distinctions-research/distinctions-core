module

public import Distinctions.Physics.Witness
public import Distinctions.Physics.Swaps

@[expose] public section

/-! # Attaining the external-witness cap
A direct three-qubit certificate for every ε in [0,1/2].
The source and the fragment agree in the Z basis. Conditional on their
common bit, the witness amplitudes are (a,b) or (b,a).
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

abbrev Three := Fin 2 × Fin 2 × Fin 2

def amplitude (a b : ℝ) (i : Three) : ℝ :=
  if i.1 = i.2.1 then (if i.1 = i.2.2 then a else b) else 0

def recordState (a b : ℝ) : Op Three :=
  of fun i j => ((amplitude a b i : ℂ) * ↑(amplitude a b j)) / 2

theorem record_density {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : Density (recordState a b) := by
  constructor
  · let V : Matrix (Fin 2) Three ℂ := of fun _ j => ↑(amplitude a b j) / 2
    have hv : recordState a b = Vᴴ * V := by
      ext i j
      simp [recordState, V, mul_apply, Fin.sum_univ_two]
      ring
    rw [hv]
    exact posSemidef_conjTranspose_mul_self _
  · have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast h
    simp [trace, recordState, amplitude, Fintype.sum_prod_type, Fin.sum_univ_two]
    linear_combination hc

set_option maxHeartbeats 800000 in
theorem record_bias (a b : ℝ) :
    mean (recordState a b) (Z ⊗ₖ ((1 : Qubit) ⊗ₖ Z)) = a ^ 2 - b ^ 2 := by
  simp [mean, trace, recordState, amplitude, Fintype.sum_prod_type, Fin.sum_univ_two,
    mul_apply, Z, one_apply, Complex.div_ofNat_re]
  ring

set_option maxHeartbeats 800000 in
theorem record_unbiased (a b : ℝ) :
    mean (recordState a b) (Z ⊗ₖ (1 : Op (Fin 2 × Fin 2))) = 0 := by
  simp [mean, trace, recordState, amplitude, Fintype.sum_prod_type, Fin.sum_univ_two,
    mul_apply, Z, one_apply, Complex.div_ofNat_re]
  ring

set_option maxHeartbeats 800000 in
theorem record_Z (a b x z : ℝ) :
    mean (recordState a b) (Z ⊗ₖ (axis x z ⊗ₖ (1 : Qubit))) = (a ^ 2 + b ^ 2) * z := by
  simp [mean, trace, recordState, amplitude, Fintype.sum_prod_type, Fin.sum_univ_two,
    mul_apply, Z, axis, one_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

set_option maxHeartbeats 800000 in
theorem record_X (a b x z : ℝ) :
    mean (recordState a b) (X ⊗ₖ (axis x z ⊗ₖ (1 : Qubit))) = 2 * a * b * x := by
  simp [mean, trace, recordState, amplitude, Fintype.sum_prod_type, Fin.sum_univ_two,
    mul_apply, X, axis, one_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

/-- Theorem 6, equality. The source spin and external test are both Z.
The two tested source settings are Z and X. -/
theorem external_witness_attained {ε : ℝ} (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2) :
    ∃ (ρ : Op Three) (B B' : Qubit),
      Density ρ ∧ Reflection B ∧ Reflection B' ∧
      mean ρ (Z ⊗ₖ (1 : Op (Fin 2 × Fin 2))) = 0 ∧
      mismatch ρ Z ((1 : Qubit) ⊗ₖ Z) = ε ∧
      mean ρ (bell Z X (B ⊗ₖ (1 : Qubit)) (B' ⊗ₖ (1 : Qubit))) =
        2 * Real.sqrt (1 + 4 * ε * (1 - ε)) := by
  let a := Real.sqrt (1 - ε)
  let b := Real.sqrt ε
  let t := 2 * a * b
  let r := Real.sqrt (1 + 4 * ε * (1 - ε))
  have ha : a ^ 2 = 1 - ε := Real.sq_sqrt (by linarith)
  have hb : b ^ 2 = ε := Real.sq_sqrt hε
  have hn : a ^ 2 + b ^ 2 = 1 := by linarith
  have hd := record_density hn
  have hr : r ^ 2 = 1 + t ^ 2 := by
    have ht : t ^ 2 = 4 * ε * (1 - ε) := by
      rw [show t = 2 * a * b from rfl, mul_pow, mul_pow, ha, hb]
      ring
    rw [ht]
    exact Real.sq_sqrt (by rw [← ht]; nlinarith [sq_nonneg t])
  have hr0 : r ≠ 0 := by intro hz; rw [hz] at hr; nlinarith [sq_nonneg t]
  have haxis : (t / r) ^ 2 + (1 / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hr0)]
    linarith
  refine ⟨recordState a b, axis (t / r) (1 / r), axis (-(t / r)) (1 / r), hd,
    axis_reflection haxis, axis_reflection (by rw [neg_sq, haxis]), record_unbiased a b, ?_, ?_⟩
  · have h := mismatch_bias hd Z ((1 : Qubit) ⊗ₖ Z)
    rw [record_bias] at h
    linarith
  · rw [bell, mean_add, mean_add, mean_sub, record_Z, record_Z, record_X, record_X, hn]
    change 1 * (1 / r) + 1 * (1 / r) + (t * (t / r) - t * -(t / r)) = 2 * r
    field_simp
    linarith

end Distinctions.Physics
