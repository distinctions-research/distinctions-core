module

public import Distinctions.Cones.Single

@[expose] public section

/-!
# Two-use perfect transmission through the private target

Signals and cones, §§2–3. The first use copies the sending bit to a fresh
target in the computational basis. A single calibrated unitary at the
target maps those two values to eigenstates of the relative block W.
For the second use, reset the sender to one and the receiver to plus.
After tracing out the target, the two receiver states are orthogonal.
-/

noncomputable section
namespace Distinctions.Cones.Cut

open Matrix FiniteMatrixQuantum Physics
open scoped Kronecker ComplexOrder

variable {A : Blocks}

/-- Rank-one projector on a computational basis value. -/
def basis {ι : Type} [DecidableEq ι] (b : ι) : Op ι :=
  of fun i j => if i = b ∧ j = b then 1 else 0

theorem basis_density {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι) : Density (basis b) := by
  have h : (basis b)ᴴ * basis b = basis b := by
    ext x y
    by_cases hx : x = b <;> by_cases hy : y = b <;>
      simp [basis, mul_apply, hx, hy, apply_ite, ite_mul, mul_ite]
  exact ⟨h ▸ posSemidef_conjTranspose_mul_self (basis b), by simp [basis, trace]⟩

/-- The first use, including both controls. -/
def firstJoint (A : Blocks) (b : Fin 2) :=
  controlled A * (basis (b, (1 : Fin 2)) ⊗ₖ zeroState) * (controlled A)ᴴ

/-- Action of the full gate on basis controls and any target input. -/
theorem controlled_on_basis (A : Blocks) (b c : Fin 2) (σ : Qubit) :
    controlled A * (basis (b,c) ⊗ₖ σ) * (controlled A)ᴴ =
      basis (b,c) ⊗ₖ (A b c * σ * (A b c)ᴴ) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [controlled, mul_apply, Fintype.sum_prod_type, of_apply, conjTranspose_apply,
    apply_ite star, star_zero, kroneckerMap_apply, ite_mul, mul_ite,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, zero_mul, mul_zero]
  by_cases hi : i = (b,c) <;> by_cases hj : j = (b,c) <;> simp [basis, hi, hj]

private theorem phase_cancel {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

theorem first_record (h : Lift A) (b : Fin 2) :
    A b 1 * zeroState * (A b 1)ᴴ = basis b := by
  have h0 := phase_cancel h.2.1.2.2.1
  have h1 := phase_cancel h.2.2.2.2.2.2
  rw [Complex.star_def] at h0 h1
  ext i j
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [zeroState, basis, mul_apply, Fin.sum_univ_two, h.2.1.2.1, h.2.2.2.1, h0, h1]

theorem first_joint (h : Lift A) (b : Fin 2) :
    firstJoint A b = basis (b, (1 : Fin 2)) ⊗ₖ basis b := by
  rw [firstJoint, controlled_on_basis, first_record h]

/-- Relative block that determines the phase at the receiving control. -/
def relative (A : Blocks) := (A 1 0)ᴴ * A 1 1

theorem relative_flip (h : Lift A) : FlipPhase (relative A) := by
  have hd := h.2.2.1
  have hf := h.2.2.2
  simp [relative, FlipPhase, mul_apply, Fin.sum_univ_two, hd.1, hd.2.1, hf.1, hf.2.1,
    norm_mul, hd.2.2.1, hd.2.2.2, hf.2.2.1, hf.2.2.2]

/-- A phase-adjusted Hadamard gate to be applied at the target. -/
def encoder (z : ℂ) : Qubit := Real.sqrt (1 / 2) • (!![1, 1; z, -z] : Qubit)

theorem encoder_unitary {z : ℂ} (hz : ‖z‖ = 1) : (encoder z)ᴴ * encoder z = 1 := by
  let M : Qubit := !![1, 1; z, -z]
  have hc := phase_cancel hz
  rw [Complex.star_def] at hc
  have hM : Mᴴ * M = (2 : ℝ) • (1 : Qubit) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, mul_apply, one_apply, Fin.sum_univ_two, Complex.real_smul,
        mul_comm (starRingEnd ℂ z) z, hc] <;> ring
  change (Real.sqrt (1 / 2) • M)ᴴ * (Real.sqrt (1 / 2) • M) = 1
  rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
    Real.mul_self_sqrt (by norm_num), hM, smul_smul]
  norm_num


/-- Eigenvalue and encoder phase for a general off-diagonal unitary.
The square root of b/a fixes the relative phase in the two eigenvectors. -/
theorem flip_eigenbasis {W : Qubit} (hf : FlipPhase W) :
    ∃ z u : ℂ, ‖z‖ = 1 ∧ ‖u‖ = 1 ∧ W * encoder z = encoder z * (u • Z) := by
  let a := W 0 1
  let b := W 1 0
  have ha : ‖a‖ = 1 := hf.2.2.1
  have hb : ‖b‖ = 1 := hf.2.2.2
  have ha' : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; norm_num)
  have hb' : b ≠ 0 := norm_pos_iff.mp (by rw [hb]; norm_num)
  let z := Complex.exp (Complex.log (b / a) / 2)
  have hs : z * z = b / a := by
    rw [show z = Complex.exp (Complex.log (b / a) / 2) from rfl,
      ← Complex.exp_add, add_halves, Complex.exp_log (div_ne_zero hb' ha')]
  have hz : ‖z‖ = 1 := by
    have h := congrArg norm hs
    rw [norm_mul, norm_div, ha, hb, div_one] at h
    nlinarith [norm_nonneg z]
  let u := a * z
  have hu : ‖u‖ = 1 := by rw [show u = a * z from rfl, norm_mul, ha, hz, one_mul]
  have he : z * u = b := by
    rw [show u = a * z from rfl, mul_left_comm, hs, mul_div_cancel₀ _ ha']
  refine ⟨z, u, hz, hu, ?_⟩
  rw [encoder, mul_smul_comm, smul_mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z, mul_apply, Fin.sum_univ_two, hf.1, hf.2.1, he, b] <;> rfl

/-- Use the same local target unitary for both input bits. -/
def relayState (A : Blocks) (E : Qubit) (b : Fin 2) :=
  E * (A b 1 * zeroState * (A b 1)ᴴ) * Eᴴ

theorem relay_density (h : Lift A) {E : Qubit} (he : Eᴴ * E = 1) (b : Fin 2) :
    Density (relayState A E b) := by
  rw [relayState, first_record h]
  exact ⟨(basis_density b).psd.mul_mul_conjTranspose_same E, by
    rw [trace_mul_cycle, he, one_mul, (basis_density b).normalized]⟩


def kick (u : ℂ) (b : Fin 2) := if b = 0 then u else -u

theorem relay_eigenstate (h : Lift A) {E : Qubit} {u : ℂ}
    (hdiag : relative A * E = E * (u • Z)) (b : Fin 2) :
    relative A * relayState A E b = kick u b • relayState A E b := by
  have he : (u • Z) * basis b = kick u b • basis b := by
    ext i j
    fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [basis, kick, Z, mul_apply, Fin.sum_univ_two]
  rw [relayState, first_record h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hdiag,
    Matrix.mul_assoc E _ (basis b), he, mul_smul_comm, smul_mul_assoc]

theorem relay_factor (h : Lift A) {E : Qubit} {u : ℂ} (he : Eᴴ * E = 1)
    (hdiag : relative A * E = E * (u • Z)) (b : Fin 2) :
    factor A (relayState A E b) 1 1 0 = kick u b := by
  change (relayState A E b * relative A).trace = _
  rw [trace_mul_comm, relay_eigenstate h hdiag, trace_smul, (relay_density h he b).normalized,
    smul_eq_mul, mul_one]

/-- Second use. Reset the sender to one and the receiving control to plus. -/
def doubleOut (A : Blocks) (E : Qubit) (b : Fin 2) :=
  out A 1 ready (relayState A E b)

theorem double_density (h : Lift A) {E : Qubit} (he : Eᴴ * E = 1) (b : Fin 2) :
    Density (doubleOut A E b) :=
  out_density h 1 ready_density (relay_density h he b)

/-- A target with a unit-modulus phase factor rotates the receiver state. -/
theorem target_output (h : Lift A) {σ : Qubit} {v : ℂ}
    (hs : Density σ) (hv : ‖v‖ = 1) (hk : factor A σ 1 1 0 = v) :
    out A 1 ready σ = rotated ready v := by
  have hd (i : Fin 2) : factor A σ 1 i i = 1 := by
    rw [factor, unit_blocks h, mul_one, hs.normalized]
  have hk' := reverse_factor A hs 1 0 1
  rw [hk] at hk'
  have hc := phase_cancel hv
  rw [Complex.star_def] at hc
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [out, step_apply, rotated_apply]
  congr 1
  change factor A σ 1 i j = φ v i * star (φ v j)
  fin_cases i <;> fin_cases j <;> simp [hd, hk, hk', φ, hc]

/-- The reduced state has the new relative phase on its lower-left entry. -/
theorem double_state (h : Lift A) {E : Qubit} {u : ℂ} (he : Eᴴ * E = 1)
    (hu : ‖u‖ = 1) (hdiag : relative A * E = E * (u • Z)) (b : Fin 2) :
    doubleOut A E b = rotated ready (kick u b) := by
  have hz : ‖kick u b‖ = 1 := by unfold kick; split <;> simp [hu]
  exact target_output h (relay_density h he b) hz (relay_factor h he hdiag b)

/-- Orthogonality of the receiver states at opposite phases. -/
theorem opposite_phases {u : ℂ} (hu : ‖u‖ = 1) :
    rotated ready u * rotated ready (-u) = 0 := by
  have hc := phase_cancel hu
  rw [Complex.star_def] at hc
  ext ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rotated_apply,
      ready, plusSpin, φ, mul_comm (starRingEnd ℂ u) u, hc] <;>
    ring_nf <;> simp [mul_comm (starRingEnd ℂ u) u, hc] <;> ring


theorem read_phase {u : ℂ} (hu : ‖u‖ = 1) :
    mean (rotated ready u) (test u) = 1 ∧ mean (rotated ready (-u)) (test u) = -1 := by
  have hv (v : ℂ) : mean (rotated ready v) (test u) = (v * star u / 2 + star v * u / 2).re := by
    unfold mean
    congr 1
    simp [trace, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, rotated_apply,
      test, ready, plusSpin, φ]
    ring
  rw [hv, hv, star_neg, neg_mul, neg_mul, mul_comm (star u) u, phase_cancel hu]
  norm_num

/-- One local unitary and one local measurement work simultaneously
for both messages. The target is discarded before measuring the receiver. -/
theorem double_certified (h : Lift A) :
    ∃ (E : Qubit) (T : Op R), Eᴴ * E = 1 ∧ Binary T ∧
      doubleOut A E 0 * doubleOut A E 1 = 0 ∧
      mean (doubleOut A E 0) T = 1 ∧ mean (doubleOut A E 1) T = -1 := by
  obtain ⟨z, u, hz, hu, hd⟩ := flip_eigenbasis (relative_flip h)
  have he := encoder_unitary hz
  refine ⟨encoder z, test u, he, test_binary hu, ?_⟩
  rw [double_state h he hu hd, double_state h he hu hd]
  exact ⟨opposite_phases hu, read_phase hu⟩

/-- Every calibrated lift attains distance one in two uses. -/
theorem double_attained (h : Lift A) :
    ∃ (E : Qubit) (he : Eᴴ * E = 1),
      traceDistance (double_density h he 0) (double_density h he 1) = 1 := by
  obtain ⟨E, T, he, ht, _, h0, h1⟩ := double_certified h
  refine ⟨E, he, le_antisymm (trace_range _ _).2 ?_⟩
  have hl := trace_bound (double_density h he 0) (double_density h he 1) ht
  rw [h0, h1] at hl
  linarith

theorem double_both_ways (h : Lift A) :
    (∃ (E : Qubit) (he : Eᴴ * E = 1),
      traceDistance (double_density h he 0) (double_density h he 1) = 1) ∧
    (∃ (E : Qubit) (he : Eᴴ * E = 1),
      traceDistance (double_density (reverse_lift h) he 0)
        (double_density (reverse_lift h) he 1) = 1) :=
  ⟨double_attained h, double_attained (reverse_lift h)⟩

end Distinctions.Cones.Cut
