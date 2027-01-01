module

public import Distinctions.Physics.QubitTests

@[expose] public section

/-! # CHSH reduction on one qubit
It suffices to bound traceless reflections on the source and the constant
strategy. The remote system can have any finite dimension.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {κ : Type} [Fintype κ]

def row (ρ : Op (Fin 2 × κ)) (B : Op κ) : Qubit →ₗ[ℝ] ℝ where
  toFun A := mean ρ (A ⊗ₖ B)
  map_add' _ _ := by rw [add_kronecker, mean_add]
  map_smul' _ _ := by rw [smul_kronecker, mean_smul]; rfl

theorem row_apply (ρ : Op (Fin 2 × κ)) (B : Op κ) (A : Qubit) :
    row ρ B A = mean ρ (A ⊗ₖ B) := rfl

theorem bell_rows (ρ : Op (Fin 2 × κ)) (A A' : Qubit) (B B' : Op κ) :
    mean ρ (bell A A' B B') = row ρ (B + B') A + row ρ (B - B') A' := by
  simp only [bell, row_apply, kronecker_add, tensor_sub_right, mean_add, mean_sub]

theorem row_extreme (f : Qubit →ₗ[ℝ] ℝ) {A : Qubit} (ha : Binary A) :
    ∃ Q : Qubit, Reflection Q ∧ Q.trace = 0 ∧ |f A| ≤ max |f 1| |f Q| := by
  obtain ⟨Q, x, y, hq, hz, hxy, rfl⟩ := qubit_binary_decomposition ha
  refine ⟨Q, hq, hz, ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let m := max |f 1| |f Q|
  calc
    _ ≤ |x * f 1| + |y * f Q| := abs_add_le _ _
    _ ≤ |x| * m + |y| * m := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ ≤ m := by
      rw [← add_mul]
      exact mul_le_of_le_one_left (le_trans (abs_nonneg _) (le_max_left _ _)) hxy

variable [DecidableEq κ]

/-- For an arbitrary positive weight on the source, the remote signed
expectation lies between minus and plus the weight's total mass. -/
theorem weighted_mean_bound {ρ : Op (Fin 2 × κ)} {P : Qubit} {B : Op κ}
    (hρ : Density ρ) (hp : P.PosSemidef) (hb : Binary B) :
    |mean ρ (P ⊗ₖ B)| ≤ mean ρ (P ⊗ₖ (1 : Op κ)) := by
  have hl := hρ.nonneg (psd_tensor hp hb.plus)
  have hu := hρ.nonneg (psd_tensor hp hb.minus)
  rw [kronecker_add, mean_add] at hl
  rw [tensor_sub_right, mean_sub] at hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem constant_rows {ρ : Op (Fin 2 × κ)} {Q : Qubit} {B B' : Op κ}
    (hρ : Density ρ) (hq : Binary Q) (hb : Binary B) (hb' : Binary B') :
    |row ρ (B + B') 1| + |row ρ (B - B') Q| ≤ 2 ∧
    |row ρ (B + B') Q| + |row ρ (B - B') 1| ≤ 2 := by
  have h1 := abs_le.mp (weighted_mean_bound hρ hq.plus hb)
  have h2 := abs_le.mp (weighted_mean_bound hρ hq.minus hb)
  have h3 := abs_le.mp (weighted_mean_bound hρ hq.plus hb')
  have h4 := abs_le.mp (weighted_mean_bound hρ hq.minus hb')
  simp only [add_kronecker, tensor_sub_left, mean_add, mean_sub, one_kronecker_one,
    hρ.mean_one] at h1 h2 h3 h4
  simp only [row_apply, kronecker_add, tensor_sub_right, mean_add, mean_sub, abs_eq_max_neg,
    max_add, add_max, max_le_iff]
  constructor <;> constructor <;> constructor <;> linarith

/-- Extend any uniform spin bound at least two to arbitrary binary source settings. -/
theorem binary_chsh_of_spin {ρ : Op (Fin 2 × κ)} {A A' : Qubit} {B B' : Op κ} {c : ℝ}
    (hρ : Density ρ) (ha : Binary A) (ha' : Binary A') (hb : Binary B) (hb' : Binary B')
    (hc : 2 ≤ c)
    (hspin : ∀ Q R : Qubit, Reflection Q → Reflection R → Q.trace = 0 → R.trace = 0 →
      |mean ρ (bell Q R B B')| ≤ c) :
    |mean ρ (bell A A' B B')| ≤ c := by
  obtain ⟨Q, hq, hq0, hl⟩ := row_extreme (row ρ (B + B')) ha
  obtain ⟨R, hr, hr0, hr'⟩ := row_extreme (row ρ (B - B')) ha'
  rw [bell_rows]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add hl hr') ?_)
  rw [max_add, add_max, add_max]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · exact (constant_rows hρ (reflection_binary identity_reflection) hb hb').1.trans hc
  · exact (constant_rows hρ (reflection_binary hr) hb hb').1.trans hc
  · exact (constant_rows hρ (reflection_binary hq) hb hb').2.trans hc
  · have hp := abs_le.mp (hspin Q R hq hr hq0 hr0)
    have hm := abs_le.mp (hspin Q (-R) hq (negative_reflection hr) hq0 (by simp [hr0]))
    rw [bell_rows] at hp
    rw [bell_rows, map_neg] at hm
    simp only [abs_eq_max_neg, max_add, add_max, max_le_iff]
    constructor <;> constructor <;> linarith

end Distinctions.Physics
