module

public import Distinctions.Observer.RefillPair

@[expose] public section

/-!
# Reaching the two-port bound

On coordinate zero prepare its trine direction. On the other two
coordinates keep the difference and stretch the sum by √3. This
orthonormalizes the corresponding columns of the projection.
-/

noncomputable section
namespace Distinctions.Observer.Refill

open Finset Matrix

private def scale : ℂ := ((Real.sqrt 3 : ℂ) - 1) / 2

private theorem self_scale : star scale = scale := by simp [scale]

private theorem quadratic : scale^2 + scale = 1/2 := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  unfold scale
  linear_combination h/4

private def adjusted (k : Slot) : Vec :=
  vertex k + scale • (vertex 1 + vertex 2)

private theorem against (k : Slot) (hk : k = 1 ∨ k = 2) :
    star (vertex k) ⬝ᵥ (vertex 1 + vertex 2) = 1/3 ∧
    star (vertex 1 + vertex 2) ⬝ᵥ vertex k = 1/3 := by
  have h : (1:Slot) ≠ 2 := by decide
  rcases hk with rfl|rfl <;>
    norm_num [star_add,dotProduct_add,add_dotProduct,trine,h,Ne.symm h]

private theorem ortho (k l : Slot) (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) :
    star (adjusted k) ⬝ᵥ adjusted l = if k = l then 1 else 0 := by
  have h : star (vertex 1 + vertex 2) ⬝ᵥ (vertex 1 + vertex 2) = 2/3 := by
    rw [dotProduct_add,(against 1 (.inl rfl)).2,(against 2 (.inr rfl)).2]
    norm_num
  unfold adjusted
  rw [star_add,add_dotProduct,dotProduct_add,dotProduct_add,star_smul,self_scale,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,h,(against k hk).1,
    (against l hl).2,trine]
  simp only [smul_eq_mul]
  split <;> linear_combination 2/3 * quadratic

private def branchTwo : Box :=
  Matrix.of fun j i => if i = 0 then 0 else adjusted i j

def polar : Bool → Box := fun d => if d then branchTwo else prepare 0

private theorem two_column (i : Slot) :
    column branchTwo i = if i = 0 then 0 else adjusted i := by
  funext j
  by_cases h : i = 0 <;> simp [h,column,branchTwo]

private theorem col_zero :
    star (column (prepare 0) 0) ⬝ᵥ column (prepare 0) 0 = 1 := by
  have h := congrArg (fun m : Box => m 0 0) prepared
  dsimp only at h
  rw [Matrix.sum_apply] at h
  have g (i : Slot) :
      ((prepare i)ᴴ * prepare i) 0 0 = star (column (prepare i) 0) ⬝ᵥ column (prepare i) 0 := rfl
  simp only [g,Matrix.one_apply_eq] at h
  rw [sum_eq_single 0] at h
  · exact h
  · intro i _ hi; simp [prepare_column,hi]
  · simp

theorem polar_complete : Complete polar := by
  unfold Complete
  ext i j
  rw [Matrix.sum_apply,Fintype.sum_bool,Matrix.one_apply]
  change (star (column branchTwo i) ⬝ᵥ column branchTwo j) +
    (star (column (prepare 0) i) ⬝ᵥ column (prepare 0) j) = _
  rw [two_column,two_column]
  have hl : ∀ k : Slot, k ≠ 0 → k = 1 ∨ k = 2 := by decide
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; simp [col_zero]
    · simp [prepare_column,hj,Ne.symm hj]
  · by_cases hj : j = 0
    · subst j; simp [prepare_column,hi,Ne.symm hi]
    · simp [prepare_column,hi,hj,Ne.symm hi,Ne.symm hj,ortho i j (hl i hi) (hl j hj)]

private theorem one_column (k : Slot) (hk : k = 1 ∨ k = 2) :
    amplitude branchTwo k = 2/3 + scale * (1/3) := by
  have hn : k ≠ 0 := by rcases hk with rfl|rfl <;> decide
  rw [amplitude,two_column,if_neg hn,adjusted,dotProduct_add,trine,if_pos rfl,
    dotProduct_smul,(against k hk).1,smul_eq_mul]

private theorem first : ‖amplitude (prepare 0) 0‖^2 = 2/3 := by
  rw [amplitude,prepare_column,if_pos rfl,dotProduct_smul,trine,if_pos rfl,
      smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by norm_num)]
  norm_num

theorem polar_score : binaryScore polar = (1+1/Real.sqrt 3)/2 := by
  have a : amplitude (prepare 0) 1 = 0 := by simp [amplitude,prepare_column]
  have b : amplitude (prepare 0) 2 = 0 := by
    have h : (0:Slot) ≠ 2 := by decide
    simp [amplitude,prepare_column,h]
  have c : amplitude branchTwo 0 = 0 := by simp [amplitude,two_column]
  have d : amplitude branchTwo 1 + amplitude branchTwo 2 =
      ((1+Real.sqrt 3/3 : ℝ) : ℂ) := by
    rw [one_column 1 (.inl rfl),one_column 2 (.inr rfl)]
    unfold scale
    push_cast
    ring
  have g : 1/Real.sqrt 3 = Real.sqrt 3/3 := by
    apply (div_eq_div_iff (by positivity) (by norm_num : (3:ℝ) ≠ 0)).mpr
    rw [one_mul,← sq,Real.sq_sqrt (by norm_num)]
  rw [split,g]
  simp only [Fintype.sum_bool,polar,if_true,Bool.false_eq_true,if_false,a,b,c,d,first,
    norm_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add,add_zero,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem binary_optimum :
    IsGreatest {v : ℝ | ∃ (J : Type) (_ : Fintype J) (B : J → Box),
      Complete B ∧ v = binaryScore B} ((1+1/Real.sqrt 3)/2) := by
  constructor
  · exact ⟨Bool,inferInstance,polar,polar_complete,polar_score.symm⟩
  · rintro v ⟨J,_,B,h,rfl⟩
    exact paired_upper h

end Distinctions.Observer.Refill
