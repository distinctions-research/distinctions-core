module

public import Distinctions.Physics.CHSH

@[expose] public section

/-! # The swap measurements and their Bell correlations
The Physics of a Record, §§8, 11. The starting point is the two-dimensional
multiplicity space, in the basis of §8. No spin decomposition is assumed by
the CHSH bound in the preceding module.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

/-- The real Pauli plane. -/
def axis (x z : ℝ) : Qubit := !![↑z, ↑x; ↑x, -↑z]

theorem axis_pauli (x z : ℝ) : axis x z = x • X + z • Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis, X, Z, Complex.real_smul]

theorem axis_reflection {x z : ℝ} (h : x ^ 2 + z ^ 2 = 1) : Reflection (axis x z) := by
  constructor
  · unfold IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axis]
  · have h' : (x : ℂ) ^ 2 + (z : ℂ) ^ 2 = 1 := by exact_mod_cast h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axis, mul_fin_two, one_fin_two] <;>
      first | ring1 | linear_combination h'

/-- Pair swaps in the chosen multiplicity basis. -/
def P12 : Qubit := Z
def P23 : Qubit := axis (Real.sqrt 3 / 2) (-1 / 2)
def P13 : Qubit := axis (-Real.sqrt 3 / 2) (-1 / 2)

theorem P12_axis : P12 = axis 0 1 := by simp [P12, axis, Z]

theorem swap_reflections : Reflection P12 ∧ Reflection P23 ∧ Reflection P13 := by
  refine ⟨Z_reflection, axis_reflection ?_, axis_reflection ?_⟩ <;>
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem swap_sum : P12 + P23 + P13 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P12, P23, P13, axis, Z] <;> ring

theorem swap_conjugation : P12 * P23 * P12 = P13 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P12, P23, P13, axis, Z, mul_fin_two] <;> ring

/-- The normalized projector onto (|00⟩ + |11⟩)/√2. -/
def bellPair : Op (Fin 2 × Fin 2) :=
  of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then 1 / 2 else 0

theorem bellPair_density : Density bellPair := by
  constructor
  · let V : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
      of fun _ j => if j.1 = j.2 then 1 / 2 else 0
    have hv : bellPair = Vᴴ * V := by
      ext i j
      by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
        norm_num [bellPair, V, mul_apply, Fin.sum_univ_two, hi, hj]
    rw [hv]
    exact posSemidef_conjTranspose_mul_self _
  · norm_num [bellPair, trace, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A direct trace computation on the state, including the transpose for complex tests. -/
theorem bellPair_trace (A B : Qubit) :
    (bellPair * (A ⊗ₖ B)).trace = (A * Bᵀ).trace / 2 := by
  simp [bellPair, trace, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem axis_mean (x z y w : ℝ) :
    mean bellPair (axis x z ⊗ₖ axis y w) = x * y + z * w := by
  have ht : (axis y w)ᵀ = axis y w := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [mean, bellPair_trace, ht]
  simp [axis, trace, mul_apply, Fin.sum_univ_two, Complex.div_ofNat_re]
  ring

/-- The four correlations on the maximally entangled multiplicity pair. -/
theorem swap_correlations :
    mean bellPair (P12 ⊗ₖ (-P13)) = 1 / 2 ∧
    mean bellPair (P12 ⊗ₖ P12) = 1 ∧
    mean bellPair (P23 ⊗ₖ (-P13)) = 1 / 2 ∧
    mean bellPair (P23 ⊗ₖ P12) = -1 / 2 := by
  have hneg : -P13 = axis (Real.sqrt 3 / 2) (1 / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P13, axis] <;> ring
  rw [P12_axis, hneg]
  simp only [P23, axis_mean]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem swap_chsh : mean bellPair (bell P12 P23 (-P13) P12) = 5 / 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := swap_correlations
  rw [bell, mean_add, mean_add, mean_sub, h00, h01, h10, h11]
  norm_num

end Distinctions.Physics
