module

public import Distinctions.Blind.Quaternion

@[expose] public section

/-!
# The full projective doublet fiber

All pure binary letters with maximally mixed first marginal occur in
the four-real-coordinate chart up to a scalar phase. The second marginal
is then maximally mixed as well. The projectors identify precisely
antipodal parameters, including at non-real entries of the amplitudes.
-/
noncomputable section
namespace Distinctions.Blind
open Matrix FiniteMatrixQuantum

def coordinates (A : Qubit) : Axis :=
  ![(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im]

theorem coordinates_quat (r : Axis) : coordinates (quat r) = r := by
  funext i
  fin_cases i <;> simp [coordinates,quat]

theorem quat_coordinates {A : Qubit} (hu : Aᴴ * A = 1) (hd : det A = 1) :
    quat (coordinates A) = A := by
  have ha : Aᴴ = A.adjugate := by
    have h : A * A.adjugate = 1 := by rw [mul_adjugate,hd,one_smul]
    rw [← Matrix.mul_one Aᴴ, ← h, ← Matrix.mul_assoc, hu, one_mul]
  rw [adjugate_fin_two] at ha
  have h₀ := congrArg (fun M : Qubit => M 0 0) ha
  have h₁ := congrArg (fun M : Qubit => M 1 0) ha
  simp [Complex.star_def, Complex.ext_iff] at h₀ h₁
  ext i j
  apply Complex.ext
  all_goals fin_cases i <;> fin_cases j <;> simp [quat,coordinates] <;>
    linarith [h₀.1,h₀.2,h₁.1,h₁.2]

/-- Remove the phase of the determinant, choosing either square root. -/
theorem phase_reduce {A : Qubit} (hu : Aᴴ * A = 1) :
    ∃ z : ℂ, star z * z = 1 ∧ ∃ r : Axis, UnitAxis r ∧ z • A = quat r := by
  have h := congrArg Matrix.det hu
  rw [det_mul,det_conjTranspose,det_one] at h
  have hn := right_ne_zero_of_mul_eq_one h
  let z := Complex.exp (Complex.log (det A) / 2)
  have hz : z ^ 2 = det A := by
    rw [pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hn]
  have h₁ : star z * z = 1 := by
    have hh : (star z * z)^2 = 1 := by rw [mul_pow, ← star_pow, hz, h]
    rcases sq_eq_one_iff.mp hh with e|e
    · exact e
    rw [mul_comm,Complex.star_def,Complex.mul_conj] at e
    have h' := congrArg Complex.re e
    simp at h'
    linarith [Complex.normSq_nonneg z]
  let B := z⁻¹ • A
  have hb : Bᴴ * B = 1 := by
    rw [show B = z⁻¹ • A from rfl, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, star_inv₀, ← mul_inv, h₁, inv_one, one_smul, hu]
  have hd : det B = 1 := by
    rw [show B = z⁻¹ • A from rfl, det_smul,Fintype.card_fin, inv_pow, hz, inv_mul_cancel₀ hn]
  have he := quat_coordinates hb hd
  refine ⟨z⁻¹, by rw [star_inv₀, ← mul_inv, h₁, inv_one],coordinates B,?_,he.symm⟩
  apply Complex.ofReal_inj.mp
  rw [← quat_det,he,hd,Complex.ofReal_one]

theorem joint_phase {ι κ : Type} (A : Matrix ι κ ℂ) {z : ℂ} (hz : star z * z = 1) :
    joint (z • A) = joint A := by
  ext i j
  simp only [joint, Matrix.of_apply, Matrix.smul_apply,smul_eq_mul,StarMul.star_mul]
  linear_combination (A i.1 i.2 * star (A j.1 j.2)) * hz

theorem letter_cover {A : Qubit} (ha : partialTrace (joint A) = mixed) :
    ∃ r : Axis, UnitAxis r ∧ joint A = joint (letter r) := by
  rw [first_joint] at ha
  let U := scale⁻¹ • A
  have hu : U * Uᴴ = 1 := by
    rw [show U = scale⁻¹ • A from rfl, conjTranspose_smul, star_inv₀, star_scale,
      Matrix.smul_mul,Matrix.mul_smul, smul_smul, ← mul_inv, scale_square,ha,mixed,
      inv_smul_smul₀ (by norm_num : (1:ℂ)/2 ≠ 0)]
  obtain ⟨z,hz,r,hr,h⟩ := phase_reduce (mul_eq_one_comm.mp hu)
  refine ⟨r,hr,?_⟩
  rw [letter,← h,smul_comm scale z,joint_phase _ hz,
    show U = scale⁻¹ • A from rfl,smul_inv_smul₀ scale_ne]

theorem second_mixed {A : Qubit} (ha : partialTrace (joint A) = mixed) :
    second (joint A) = mixed := by
  obtain ⟨r,hr,h⟩ := letter_cover ha
  rw [h, second_joint,(letter_grams hr).2,mixed,transpose_smul,transpose_one]

theorem scalar_of_joint {ι κ : Type} {A B : Matrix ι κ ℂ} (h : joint A = joint B)
    (ha : A ≠ 0) : ∃ z : ℂ, A = z • B := by
  obtain ⟨a,b,hb⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! e
    exact ha (Matrix.ext e)
  refine ⟨star (B a b) / star (A a b), Matrix.ext fun i j => ?_⟩
  have he := congrArg (fun M => M (i,j) (a,b)) h
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (star_ne_zero.mpr hb),
    mul_comm (star (B a b))]
  exact he

theorem letter_det {r : Axis} (hr : UnitAxis r) : det (letter r) = 1/2 := by
  rw [letter,det_smul,Fintype.card_fin,pow_two,scale_square,quat_det,
    show dot r r = 1 from hr,Complex.ofReal_one,mul_one]

theorem letter_neg (r : Axis) : letter (-r) = -letter r := by
  have h : quat (-r) = -quat r := by
    ext i j
    apply Complex.ext
    all_goals fin_cases i <;> fin_cases j <;> simp [quat]
  rw [letter, h, smul_neg,letter]

theorem letter_injective : Function.Injective letter := by
  intro r s e
  have h : quat r = quat s := smul_right_injective Qubit scale_ne e
  exact Function.LeftInverse.injective coordinates_quat h

/-- Exact identification of the projective parameters of the density. -/
theorem antipodal {r s : Axis} (hr : UnitAxis r) (hs : UnitAxis s) :
    joint (letter r) = joint (letter s) ↔ r = s ∨ r = -s := by
  constructor
  · intro h
    have hn : letter r ≠ 0 := by
      intro e
      have ht := letter_det hr
      rw [e, det_fin_two] at ht
      norm_num at ht
    obtain ⟨z,hz⟩ := scalar_of_joint h hn
    have h₀ := letter_det hr
    rw [hz,det_smul,Fintype.card_fin,letter_det hs] at h₀
    have hh : z^2 = 1 := by linear_combination 2 * h₀
    rcases sq_eq_one_iff.mp hh with rfl|rfl
    · exact Or.inl (letter_injective (by rw [hz,one_smul]))
    · exact Or.inr (letter_injective (by rw [hz,neg_one_smul,letter_neg]))
  · rintro (rfl|rfl)
    · rfl
    rw [letter_neg, ← neg_one_smul ℂ, joint_phase _ (by simp)]

end Distinctions.Blind
