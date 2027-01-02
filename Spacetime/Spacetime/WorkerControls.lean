module
public import Spacetime.FiveWorkers

/-!
# Attainability of the worker boundary conditions

The Rayleigh infimum is the greatest operator lower bound among scalar
multiples of the identity. A return with no success always meets the
boundary conditions. A completed output at or below the calibrated floor
admits certain success if the output Hamiltonian can be freely chosen.
-/

@[expose] public section
noncomputable section
namespace Workers
open Matrix Finset Retry
open scoped ComplexOrder MatrixOrder

theorem bounded (a b : ℤ) : BddBelow (spectrum a b) := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image (fun x => (bias a b x : ℝ)) univ_nonempty
  have lo (u : State) : (bias a b i : ℝ) * size u ≤ form a b u := by
    refine le_trans ?_ (comparison a b (fun _ => 1) u (fun _ => by norm_num))
    unfold size
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    simp only [op, sub_self, sum_const_zero, mul_zero, add_zero, mul_one, div_one]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hi j hj) (sq_nonneg _)
  refine ⟨(bias a b i : ℝ) / 20, ?_⟩
  rintro y ⟨u,w,hp,rfl⟩
  rw [le_div_iff₀ (by positivity)]
  linarith [lo u,lo w]

theorem form_bound (a b : ℤ) (u : State) : bottom a b * 20 * size u ≤ form a b u := by
  by_cases h : 0 < size u
  · have l := csInf_le (bounded a b)
      (show (form a b u + form a b u)/(20*(size u + size u)) ∈ spectrum a b from
        ⟨u,u,add_pos h h,rfl⟩)
    rw [le_div_iff₀ (by positivity)] at l
    unfold bottom
    linarith
  · have z : size u = 0 := le_antisymm (not_lt.mp h) (sum_nonneg fun i _ => sq_nonneg _)
    have t : ∀ i, u i = 0 := by
      intro i
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp
        z i (mem_univ _))
    simp [z,form,t]

theorem real_action (a b : ℤ) (u : State) (i : Site) :
    (H a b *ᵥ (fun j => (u j : ℂ))) i = (1 / 20 : ℂ) * (op a b u i : ℂ) := by
  exact applied a b u i

theorem complex_action (a b : ℤ) (z : Site → ℂ) (i : Site) :
    (H a b *ᵥ z) i = (1 / 20 : ℂ) * ↑(op a b (fun j => (z j).re) i) +
      Complex.I * ((1 / 20 : ℂ) * ↑(op a b (fun j => (z j).im) i)) := by
  have dec : z = (fun j => ((z j).re : ℂ)) + Complex.I • (fun j => ((z j).im : ℂ)) := by
    funext j; apply Complex.ext <;> simp
  conv_lhs => rw [dec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    real_action, real_action, smul_eq_mul]

theorem at_floor (a b : ℤ) : bottom a b • (1 : Sq) ≤ H a b := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro z
  apply Complex.nonneg_iff.mpr
  constructor
  · have part : (star z ⬝ᵥ (H a b - bottom a b • (1 : Sq)) *ᵥ z).re =
        (form a b (fun j => (z j).re) + form a b (fun j => (z j).im)) / 20 -
        bottom a b * (size (fun j => (z j).re) + size (fun j => (z j).im)) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct, Complex.re_sum]
      unfold form size
      rw [← sum_add_distrib, ← sum_add_distrib, Finset.sum_div, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.sub_apply, Pi.smul_apply, complex_action]
      norm_num [Complex.real_smul, Complex.mul_re, Complex.mul_im]
      ring
    rw [part]
    linarith [form_bound a b (fun i => (z i).re), form_bound a b (fun i => (z i).im)]
  · exact (Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp
      ((Forbidden.hermitian_H a b).sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))) z).symm

theorem greatest (a b : ℤ) (r : ℝ) : r • (1 : Sq) ≤ H a b ↔ r ≤ bottom a b :=
  ⟨lower_bound, fun t => (smul_le_smul_of_nonneg_right t (show (0 : Sq) ≤ 1 from
    Matrix.PosSemidef.one.nonneg)).trans (at_floor a b)⟩

theorem idempotent : bit * bit = bit := by
  rw [bit, diagonal_mul_diagonal]
  congr 1
  funext i
  simp [label]

theorem returned (a b : ℤ) (d e : ℝ) : Boundary (0 : Sq) (1 : Sq) a b d e := by
  constructor
  · simp
  · simp
  · simp [Protect, selfAdjoint.eq, Matrix.mul_sub, idempotent]
  · refine ⟨e • (1 : Sq), (bottom a b + d) • (1 : Sq), le_rfl, le_rfl, ?_⟩
    simpa [add_smul] using add_le_add_left (at_floor a b) (d • (1 : Sq))

theorem completed (a b : ℤ) (d e : ℝ) (allowed : e ≤ bottom a b + d) :
    Boundary (1 : Sq) (0 : Sq) a b d e := by
  constructor
  · simp
  · simp
  · simp [Protect]
  · refine ⟨e • (1 : Sq), (bottom a b + d) • (1 : Sq), le_rfl, le_rfl, ?_⟩
    have t := (greatest a b (e-d)).mpr (sub_le_iff_le_add.mpr allowed)
    rw [sub_smul] at t
    simpa using sub_le_iff_le_add.mp t

/-- With freely chosen boundary Hamiltonians and output space equal to
the input, the floor comparison exactly characterizes positive service. -/
theorem possible_iff (a b : ℤ) (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3)
    (hne : a ≠ b) (d e : ℝ) :
    (∃ S F : Sq, Boundary S F a b d e ∧ S ≠ 0) ↔ e ≤ bottom a b + d := by
  constructor
  · rintro ⟨S,F,h,ne⟩
    exact le_of_not_gt fun rise => ne (no_route ((joint_iff ha hb).mpr hne) h rise)
  · intro ok
    exact ⟨1,0,completed a b d e ok, one_ne_zero⟩

end Workers
