module

public import Distinctions.Physics.Correlation
public import Distinctions.Physics.Swaps

@[expose] public section

/-! # Two-qubit CHSH optimization in the record basis, §14 -/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

abbrev Pair := Fin 2 × Fin 2

def spin (p : V3) : Qubit :=
  !![↑p.z, (⟨p.x, -p.y⟩ : ℂ); (⟨p.x, p.y⟩ : ℂ), -↑p.z]

theorem spin_axis (x z : ℝ) : spin ⟨x, 0, z⟩ = axis x z := by
  simp only [spin, axis, neg_zero]
  rfl

theorem reflection_spin {A : Qubit} (ha : Reflection A) (ht : A.trace = 0) :
    ∃ p : V3, p.len = 1 ∧ A = spin p := by
  let p : V3 := ⟨(A 1 0).re, (A 1 0).im, (A 0 0).re⟩
  have h00 : ((A 0 0).re : ℂ) = A 0 0 := ha.hermitian.coe_re_apply_self 0
  have h11 : -A 0 0 = A 1 1 := by
    simpa only [trace, Fin.sum_univ_two, diag_apply, add_eq_zero_iff_neg_eq] using ht
  have h : A = spin p := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00.symm
    · exact (ha.hermitian.apply 0 1).symm
    · rfl
    · exact (congrArg Neg.neg h00 |>.trans h11).symm
  refine ⟨p, ?_, h⟩
  have hs := ha.sq
  rw [h] at hs
  have he := congrArg (fun M : Qubit => (M 0 0).re) hs
  simp [spin, mul_apply, Fin.sum_univ_two] at he
  unfold V3.len
  linarith

def flipPair (ρ : Op Pair) : Op Pair :=
  ρ.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem flip_trace (ρ : Op Pair) : (flipPair ρ).trace = ρ.trace := by
  simp [flipPair, trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem flip_density {ρ : Op Pair} (hρ : Density ρ) : Density (flipPair ρ) :=
  ⟨hρ.psd.submatrix _, (flip_trace ρ).trans hρ.normalized⟩

theorem flip_mean (ρ : Op Pair) (A B : Qubit) :
    mean (flipPair ρ) (B ⊗ₖ A) = mean ρ (A ⊗ₖ B) := by
  have hf : B ⊗ₖ A = flipPair (A ⊗ₖ B) := by ext i j; simp [flipPair, mul_comm]
  rw [hf, mean, mean]
  unfold flipPair
  rw [submatrix_mul_equiv]
  exact congrArg Complex.re (flip_trace (ρ * (A ⊗ₖ B)))

theorem flip_bell (ρ : Op Pair) (A A' B B' : Qubit) :
    mean (flipPair ρ) (bell B B' A A') = mean ρ (bell A A' B B') := by
  simp only [bell, mean_add, mean_sub, flip_mean]
  ring

/-- Correlations in the Pauli basis ordered as in §14. -/
def Table (ρ : Op Pair) (a b c : ℝ) : Prop :=
  ∀ u v : V3, mean ρ (spin u ⊗ₖ spin v) = V3.corr a b c u v

def optimum (a b : ℝ) := 2 * max 1 (Real.sqrt (a ^ 2 + b ^ 2))

theorem table_upper {ρ : Op Pair} {a b c : ℝ} (hd : Density ρ) (ht : Table ρ a b c)
    (hca : c ^ 2 ≤ a ^ 2) (hcb : c ^ 2 ≤ b ^ 2)
    {A A' B B' : Qubit} (ha : Binary A) (ha' : Binary A') (hb : Binary B) (hb' : Binary B') :
    |mean ρ (bell A A' B B')| ≤ optimum a b := by
  have h2 : 2 ≤ optimum a b := by
    unfold optimum
    linarith [le_max_left (1 : ℝ) (Real.sqrt (a ^ 2 + b ^ 2))]
  apply binary_chsh_of_spin hd ha ha' hb hb' h2
  intro Q R hq hr hq0 hr0
  rw [← flip_bell]
  apply binary_chsh_of_spin (flip_density hd) hb hb' (reflection_binary hq) (reflection_binary hr) h2
  intro F G hf hg hf0 hg0
  rw [flip_bell]
  obtain ⟨p, hp, rfl⟩ := reflection_spin hq hq0
  obtain ⟨q, hq', rfl⟩ := reflection_spin hr hr0
  obtain ⟨f, hf', rfl⟩ := reflection_spin hf hf0
  obtain ⟨g, hg', rfl⟩ := reflection_spin hg hg0
  unfold Table at ht
  simp only [bell, mean_add, mean_sub, ht]
  have hv := V3.spin_bound hca hcb hp hq' hf' hg'
  rw [← sq_abs] at hv
  apply le_trans (Real.le_sqrt_of_sq_le hv)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- Explicit maximizing settings, including a constant strategy in the low-correlation regime. -/
theorem table_attained {ρ : Op Pair} {a b c : ℝ} (hd : Density ρ) (ht : Table ρ a b c) :
    ∃ A A' B B' : Qubit, Binary A ∧ Binary A' ∧ Binary B ∧ Binary B' ∧
      mean ρ (bell A A' B B') = optimum a b := by
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases h : r ≤ 1
  · have hi : Binary (1 : Qubit) := reflection_binary identity_reflection
    refine ⟨1, 1, 1, 1, hi, hi, hi, hi, ?_⟩
    rw [optimum, max_eq_left h]
    simp only [bell, one_kronecker_one, mean_add, mean_sub, hd.mean_one]
    norm_num
  have hr : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : r ≠ 0 := by linarith
  have haxis : (b / r) ^ 2 + (a / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hr0)]
    linarith
  refine ⟨X, Z, axis (b / r) (a / r), axis (-(b / r)) (a / r),
    reflection_binary X_reflection, reflection_binary Z_reflection,
    reflection_binary (axis_reflection haxis),
    reflection_binary (axis_reflection (by rw [neg_sq, haxis])), ?_⟩
  have hX : X = axis 1 0 := by simp [X, axis]
  have hZ : Z = axis 0 1 := P12_axis
  unfold Table at ht
  rw [hX, hZ, optimum, max_eq_right (le_of_not_ge h)]
  simp only [bell, mean_add, mean_sub, ← spin_axis, ht, V3.corr,
    mul_zero, mul_one, zero_mul, zero_add, add_zero]
  change a * (a / r) + a * (a / r) + (b * (b / r) - b * -(b / r)) = 2 * r
  field_simp
  linarith

end Distinctions.Physics
