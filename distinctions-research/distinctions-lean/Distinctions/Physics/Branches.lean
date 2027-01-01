module

public import Distinctions.Physics.Gram

@[expose] public section

/-!
# Product branches without a support or phase convention

The two columns of each input matrix are normalized branch vectors.
Discarding the environment retains its Gram entries. The source and
fragment measurements can be transported independently.
-/

noncomputable section
namespace Distinctions.Physics.Branches
open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
abbrev Vectors (ι : Type) := Matrix ι (Fin 2) ℂ

def UnitCols (F : Vectors ι) := ∀ i, (Fᴴ * F) i i = 1

def control (F : Vectors ι) : Matrix (Fin 2 × ι) (Fin 2) ℂ :=
  of fun i j => if i.1 = j then F i.2 j else 0

def half (G : Qubit) : Qubit := of fun i j => G j i / 2

omit [Fintype ι] in
def reduced (F : Vectors ι) (G : Qubit) : Op (Fin 2 × ι) :=
  control F * half G * (control F)ᴴ

omit [Fintype ι] in
theorem reduced_apply (F : Vectors ι) (G : Qubit) (i j : Fin 2 × ι) :
    reduced F G i j = F i.2 i.1 * (G j.1 i.1 / 2) * star (F j.2 j.1) := by
  rcases j with ⟨j,y⟩
  fin_cases j <;>
    simp [reduced, control, half, mul_apply, ite_mul, mul_ite]

/-- Two-branch joint density matrix as the normalized outer product. -/
def amplitude (F : Vectors ι) (E : Vectors μ) (i : (Fin 2 × ι) × μ) :=
  F i.1.2 i.1.1 * E i.2 i.1.1

def joint (F : Vectors ι) (E : Vectors μ) : Op ((Fin 2 × ι) × μ) :=
  of fun i j => amplitude F E i * star (amplitude F E j) / 2

omit [Fintype ι] in
theorem discard (F : Vectors ι) (E : Vectors μ) :
    partialTrace (joint F E) = reduced F (Eᴴ * E) := by
  ext i j
  rw [partialTrace_apply, reduced_apply, mul_apply, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [joint, of_apply, amplitude, StarMul.star_mul, conjTranspose_apply]
  ring

theorem joint_density {F : Vectors ι} {E : Vectors μ} (hf : UnitCols F) (he : UnitCols E) :
    Density (joint F E) := by
  constructor
  · let X : Matrix (Fin 2) ((Fin 2 × ι) × μ) ℂ := of fun _ i => star (amplitude F E i) / 2
    have h : joint F E = Xᴴ * X := by
      ext i j
      simp [joint, X, mul_apply, Fin.sum_univ_two]
      ring
    rw [h]
    exact posSemidef_conjTranspose_mul_self X
  · rw [← trace_partialTrace, discard, trace, Fintype.sum_prod_type]
    have h (i : Fin 2) : ∑ x, reduced F (Eᴴ * E) (i,x) (i,x) = (1:ℂ)/2 := by
      rw [← hf i, mul_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [reduced_apply, he i, conjTranspose_apply]
      ring
    simp_rw [diag_apply, h]
    norm_num

theorem control_test (F : Vectors ι) (A : Qubit) (B : Op ι) (i j : Fin 2) :
    ((control F)ᴴ * (A ⊗ₖ B) * control F) i j = A i j * (Fᴴ * B * F) i j := by
  simp only [mul_apply, Fintype.sum_prod_type, control, of_apply, conjTranspose_apply,
    apply_ite star, star_zero, kroneckerMap_apply, ite_mul, mul_ite,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, zero_mul, mul_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The pair of branch indices is the only index left after both tests. -/
theorem reduced_mean (F : Vectors ι) (G A : Qubit) (B : Op ι) :
    mean (reduced F G) (A ⊗ₖ B) =
      (∑ i, ∑ j, G i j / 2 * (A i j * (Fᴴ * B * F) i j)).re := by
  rw [mean, reduced, Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    trace_mul_comm]
  simp only [trace, diag_apply]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_apply]
  simp only [control_test, half, of_apply]

def gauge (d : Fin 2 → ℂ) (A : Qubit) := (diagonal d)ᴴ * A * diagonal d

theorem gauge_apply (d : Fin 2 → ℂ) (A : Qubit) (i j : Fin 2) :
    gauge d A i j = star (d i) * A i j * d j := by
  rw [gauge, mul_diagonal, mul_apply]
  simp [conjTranspose_apply, diagonal_apply, apply_ite, ite_mul]

theorem gauge_diag {d : Fin 2 → ℂ} (h : ∀ i, ‖d i‖ = 1) :
    (diagonal d)ᴴ * diagonal d = 1 := by
  ext i j
  rw [mul_diagonal, conjTranspose_apply]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, one_apply_eq, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one]
  · simp [diagonal_apply, hij, Ne.symm hij, one_apply]

theorem gauge_test {d : Fin 2 → ℂ} (h : ∀ i, ‖d i‖ = 1) {A : Qubit} (ha : Binary A) :
    Binary (gauge d A) := binary_compress (by rw [Matrix.mul_assoc, gauge_diag h, Matrix.mul_one]) ha

theorem gauge_surjective {d : Fin 2 → ℂ} (h : ∀ i, ‖d i‖ = 1) {A : Qubit} (ha : Binary A) :
    ∃ B : Qubit, Binary B ∧ gauge d B = A := by
  obtain ⟨B, hb, he⟩ := gram_test (U := (1:Qubit)) (V := diagonal d) (by rw [gauge_diag h, conjTranspose_one, Matrix.mul_one]) ha
  exact ⟨B, hb, by simpa [gauge] using he⟩

end Distinctions.Physics.Branches
