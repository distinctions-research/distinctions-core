module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What a Memory Must Do §35

A finite test on the five inverse shifts. A sum-of-squares identity
certifies a uniform lower singular value. Summing over an orthonormal
basis of the nullspace of a proposed approximation then gives a
Frobenius obstruction, and hence the quoted entrywise error tolerances.
-/

noncomputable section
namespace Distinctions.Memory.Spectral
open Real Matrix Module

abbrev Five := Fin 5
abbrev Test := Matrix Five Five ℝ

def M : Test := of fun i j => sin (((j.val : ℝ) - i.val) * π / 5)^4

private def circ (d a b : ℝ) : Test :=
  !![d,a,b,b,a; a,d,a,b,b; b,a,d,a,b; b,b,a,d,a; a,b,b,a,d]

private def a := (15 - 5 * √5) / 32
private def b := (15 + 5 * √5) / 32

private def offset (m : ℤ) := sin ((m : ℝ) * π / 5)^4

private theorem offset_neg (m : ℤ) : offset (-m) = offset m := by
  simp [offset, neg_div]
  ring

private theorem offset_one : offset 1 = a := by
  simp only [offset,Int.cast_one, one_mul,show 4 = 2*2 by decide, pow_mul, sin_sq,
    Real.cos_pi_div_five, a]
  ring_nf
  rw [show √5^4 = (√5^2)^2 by ring, show √5^3 = √5^2 * √5 by ring,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  ring

private theorem offset_two : offset 2 = b := by
  have hc : cos (2*π/5) = (√5-1)/4 := by
    rw [mul_div_assoc, cos_two_mul, Real.cos_pi_div_five]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    ring
  simp only [offset, Int.cast_ofNat, show 4 = 2*2 by decide, pow_mul, sin_sq, hc, b]
  ring_nf
  rw [show √5^4 = (√5^2)^2 by ring, show √5^3 = √5^2 * √5 by ring,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  ring

private theorem offset_three : offset 3 = b := by
  rw [← offset_two, offset, offset, Int.cast_ofNat, Int.cast_ofNat,
    show (3:ℝ)*π/5 = π - 2*π/5 by ring, sin_pi_sub]

private theorem offset_four : offset 4 = a := by
  rw [← offset_one, offset, offset, Int.cast_ofNat, Int.cast_one,
    show (4:ℝ)*π/5 = π - 1*π/5 by ring, sin_pi_sub]

private theorem table : M = circ 0 a b := by
  have h (i j : Five) : M i j = offset ((j.val : ℤ) - i.val) := by simp [M,offset]
  have h0 : offset 0 = 0 := by norm_num [offset]
  ext i j
  rw [h]
  fin_cases i <;> fin_cases j <;>
    norm_num [circ, h0, offset_neg,offset_one,offset_two,offset_three,offset_four]

private def U := circ 4 (√5-1) (-√5-1)
private def J := circ 1 1 1

set_option maxHeartbeats 2000000 in
/-- The surplus above the floor is a sum of two positive squares. -/
private theorem gram : Mᵀ * M = (25/256:ℝ) • (1 : Test) +
    (15/1024:ℝ) • (Uᵀ * U) + (140/1024:ℝ) • (Jᵀ * J) := by
  rw [table]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      U,J,circ,a,b,smul_eq_mul] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] <;> ring


private theorem norm_form (A : Test) (x : Five → ℝ) :
    x ⬝ᵥ (Aᵀ * A) *ᵥ x = ∑ i, (A *ᵥ x) i ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec,vecMul_transpose]
  simp [dotProduct,pow_two]

theorem lower_singular (x : Five → ℝ) :
    (25/256:ℝ) * (∑ i, x i ^ 2) ≤ ∑ i, (M *ᵥ x) i ^ 2 := by
  rw [← norm_form, gram]
  simp only [add_mulVec, smul_mulVec_assoc, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, norm_form]
  have he : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct,pow_two]
  rw [he]
  have h (A : Test) : 0 ≤ ∑ i, (A *ᵥ x) i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h U,h J]

abbrev V := EuclideanSpace ℝ Five

private theorem squares (x : V) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,pow_two]

private theorem bessel {ι : Type} [Fintype ι] {v : ι → V}
    (h : Orthonormal ℝ v) (r : Five → ℝ) :
    ∑ j, (r ⬝ᵥ (v j : Five → ℝ))^2 ≤ ∑ i, r i^2 := by
  let x : V := (WithLp.equiv 2 (Five → ℝ)).symm r
  have hb := h.sum_inner_products_le (s := Finset.univ) x
  rw [← squares] at hb
  simpa [x,EuclideanSpace.inner_eq_star_dotProduct,Real.norm_eq_abs,sq_abs] using hb

/-- Every lost dimension contributes at least (5/16)^2 to squared
Frobenius error, regardless of symmetry of the approximation. -/
theorem frobenius (A : Test) :
    (5 - (A.rank : ℝ)) * (25/256) ≤ ∑ i, ∑ j, (M i j - A i j)^2 := by
  let K := LinearMap.ker (toEuclideanLin A)
  let B := stdOrthonormalBasis ℝ K
  let v := K.subtypeₗᵢ ∘ B
  have hv : Orthonormal ℝ v := K.subtypeₗᵢ.orthonormal_comp_iff.mpr B.orthonormal
  have hk (j) : A *ᵥ ((v j) : Five → ℝ) = 0 := by
    have he : toEuclideanLin A (v j) = 0 := (B j).property
    exact congrArg (fun x : V => (x : Five → ℝ)) he
  have he (j) : 25/256 ≤ ∑ i, ((M-A) *ᵥ ((v j) : Five → ℝ)) i ^ 2 := by
    rw [sub_mulVec, hk, sub_zero]
    have h := lower_singular ((v j) : Five → ℝ)
    simpa only [squares, hv.norm_eq_one, one_pow, mul_one] using h
  have hd : A.rank + finrank ℝ K = 5 := by
    have h := (toEuclideanLin A).finrank_range_add_finrank_ker
    rw [toEuclideanLin_eq_toLin, ← Matrix.rank_eq_finrank_range_toLin,
      finrank_euclideanSpace] at h
    simpa [K,toEuclideanLin_eq_toLin,Five] using h
  have hd' : 5 - (A.rank : ℝ) = (finrank ℝ K : ℝ) := by
    have h : (A.rank : ℝ) + (finrank ℝ K : ℝ) = 5 := by exact_mod_cast hd
    linarith only [h]
  rw [hd']
  calc
    _ = ∑ _ : Fin (finrank ℝ K), (25/256:ℝ) := by simp
    _ ≤ ∑ j, ∑ i, ((M-A) *ᵥ ((v j) : Five → ℝ)) i ^ 2 :=
      Finset.sum_le_sum fun j _ => he j
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => bessel hv ((M-A) i)


/-- No assumption about a specific pattern model is needed to apply
the finite test. Every real matrix of small enough rank incurs error. -/
theorem entry_error {A : Test} {ε : ℝ} (h : ∀ i j, |M i j - A i j| ≤ ε) :
    5 - (A.rank : ℝ) ≤ 256 * ε^2 := by
  have hu : (∑ i, ∑ j, (M i j - A i j)^2) ≤ ∑ _ : Five, ∑ _ : Five, ε^2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      sq_le_sq.mpr ((h i j).trans (le_abs_self ε))
  simp only [Finset.sum_const, Finset.card_univ, Five, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hu
  linarith only [hu, frobenius A]

theorem rank_five : M.rank = 5 := by
  have h := entry_error (A := M) (ε := 0) (fun i j => by simp)
  have h' : (5:ℝ) ≤ M.rank := by linarith only [h]
  exact le_antisymm (Matrix.rank_le_card_width M) (by exact_mod_cast h')

theorem rank_four {A : Test} (hr : A.rank ≤ 4) {ε : ℝ}
    (h : ∀ i j, |M i j - A i j| ≤ ε) : 1/16 ≤ ε := by
  have h₀ := (abs_nonneg _).trans (h 0 0)
  have hr' : (A.rank : ℝ) ≤ 4 := by exact_mod_cast hr
  nlinarith only [entry_error h,hr',h₀]

theorem rank_three {A : Test} (hr : A.rank ≤ 3) {ε : ℝ}
    (h : ∀ i j, |M i j - A i j| ≤ ε) : √2 / 16 ≤ ε := by
  have h₀ := (abs_nonneg _).trans (h 0 0)
  have hr' : (A.rank : ℝ) ≤ 3 := by exact_mod_cast hr
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16), Real.sqrt_le_iff]
  constructor <;> nlinarith only [entry_error h,hr',h₀]

/-- Truncation to the three dominant modes. -/
def truncation := circ (-1/8) ((4-√5)/8) ((4+√5)/8)

private def weights : Matrix Five (Fin 3) ℝ :=
  let g := (1 + √5)/2
  !![1,0,0; 0,1,0; 0,0,1; 1,-g,g; g,-g,1]

theorem truncation_rank : truncation.rank ≤ 3 := by
  let first : Matrix (Fin 3) Five ℝ := of fun i j => truncation i.castSucc.castSucc j
  have he : weights * first = truncation := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weights,first,truncation,circ,mul_apply,Fin.sum_univ_succ] <;>
      ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] <;> ring
  rw [← he]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem truncation_error : ∑ i, ∑ j, (M i j - truncation i j)^2 = 2 * (5/16)^2 := by
  rw [table]
  simp [Fin.sum_univ_succ, truncation, circ, a,b]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

/-- The least rank-three Frobenius error equals √2 times 5/16. -/
theorem optimum :
    IsLeast (Set.range fun A : {A : Test // A.rank ≤ 3} =>
      √(∑ i, ∑ j, (M i j - A.val i j)^2)) (√2 * (5/16)) := by
  constructor
  · refine ⟨⟨truncation,truncation_rank⟩,?_⟩
    simp only [truncation_error, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5/16)]
  · rintro _ ⟨A,rfl⟩
    have hr : (A.val.rank : ℝ) ≤ 3 := by exact_mod_cast A.property
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [hr, frobenius A.val]

private theorem quartic_lipschitz (x y : ℝ) :
    |sin x ^ 4 - sin y ^ 4| ≤ 4 * |x-y| := by
  have hb (t : ℝ) : ‖deriv (fun z => sin z ^ 4) t‖ ≤ 4 := by
    rw [((Real.hasDerivAt_sin t).pow 4).deriv]
    simp only [Real.norm_eq_abs, abs_mul, abs_pow]
    norm_num
    have hp := pow_le_one₀ (abs_nonneg (sin t)) (Real.abs_sin_le_one t) (n := 3)
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one t)).trans
      (mul_le_of_le_one_right (by norm_num) hp)
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => ((Real.hasDerivAt_sin t).pow 4).differentiableAt)
      (fun t _ => hb t) (Set.mem_univ y) (Set.mem_univ x)

/-- The two endpoint phase errors cost at most eight times their common
bound. Simultaneous entry errors may then be added directly. -/
theorem perturbed {φ : Five → ℝ} {δ ε : ℝ} {A : Test}
    (hδ : ∀ i, |(i.val : ℝ) * π / 5 - φ i| ≤ δ)
    (hε : ∀ i j, |sin (φ j - φ i)^4 - A i j| ≤ ε) :
    ∀ i j, |M i j - A i j| ≤ 8 * δ + ε := by
  intro i j
  have h := abs_sub_le ((j.val : ℝ) * π / 5 - φ j) 0 ((i.val : ℝ) * π / 5 - φ i)
  rw [sub_zero, zero_sub,abs_neg] at h
  have hl := h.trans (add_le_add (hδ j) (hδ i))
  rw [M,of_apply]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (hε i j))
  refine (quartic_lipschitz _ _).trans ?_
  rw [show ((j.val : ℝ) - i.val) * π / 5 - (φ j - φ i) =
    (j.val * π / 5 - φ j) - (i.val * π / 5 - φ i) by ring]
  linarith only [hl]

end Distinctions.Memory.Spectral
