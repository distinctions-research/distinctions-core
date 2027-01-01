module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Triangular sums of powers of a linear isometry.  Group the powers acting
on a difference before estimating the cost of moving a map through the sum. -/

namespace Distinctions.Observer.RotationSum

open Finset

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The triangular weights start at power one and have total mass `M`. -/
noncomputable def W (R : E →ₗ[ℝ] E) (M : ℕ) (x : E) : E :=
  ∑ i ∈ range M, (2 * ((M : ℝ) - i) / (M + 1)) • (R ^ (i + 1)) x

/-- The same triangle before normalization. -/
def triangle (R : E →ₗ[ℝ] E) (M : ℕ) (x : E) : E :=
  ∑ i ∈ range M, ((M : ℝ) - i) • (R ^ (i + 1)) x

theorem W_eq (R : E →ₗ[ℝ] E) (M : ℕ) (x : E) :
    W R M x = (2 / ((M : ℝ) + 1)) • triangle R M x := by
  simp only [W, triangle, smul_sum, smul_smul, div_mul_eq_mul_div]

theorem pow_step (R : E →ₗ[ℝ] E) (n : ℕ) (v : E) :
    (R ^ (n + 1)) v = R ((R ^ n) v) := by
  rw [pow_succ', Module.End.mul_apply]

/-- Taking out the first power leaves one smaller triangle. -/
theorem triangle_succ (R : E →ₗ[ℝ] E) (M : ℕ) (x : E) :
    triangle R (M + 1) x = R (((M : ℝ) + 1) • x + triangle R M x) := by
  rw [triangle, sum_range_succ', add_comm, triangle, map_add, map_smul, map_sum]
  simp only [Nat.cast_zero, Nat.cast_succ, sub_zero, add_sub_add_right_eq_sub,
    pow_one, map_smul]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_step R (i + 1)]

/-- Telescoping leaves an unweighted sum with one extra endpoint. -/
theorem triangle_sub (R : E →ₗ[ℝ] E) (M : ℕ) (y : E) :
    triangle R M (y - R y) = ((M : ℝ) + 1) • R y -
      ∑ i ∈ range (M + 1), (R ^ (i + 1)) y := by
  induction M with
  | zero => simp [triangle]
  | succ M ih =>
    rw [triangle_succ, ih, smul_sub, sub_add_sub_cancel, map_sub, map_smul, map_sum,
      sum_range_succ' _ (M + 1)]
    simp only [Nat.cast_succ, pow_step, pow_zero, Module.End.one_apply]
    rw [add_smul ((M : ℝ) + 1), one_smul, add_sub_add_right_eq_sub]

theorem W_sub (R : E →ₗ[ℝ] E) (M : ℕ) (y : E) :
    W R M (y - R y) = (2 : ℝ) • (R y - (1 / ((M : ℝ) + 1)) •
      ∑ i ∈ range (M + 1), (R ^ (i + 1)) y) := by
  rw [W_eq, triangle_sub, smul_sub, smul_smul, div_mul_cancel₀ _ (by positivity),
    smul_sub, smul_smul, ← mul_div_assoc, mul_one]

theorem norm_triangle_le (R : E →ₗ[ℝ] E) (hR : ∀ v, ‖R v‖ = ‖v‖) (M : ℕ) (v : E) :
    ‖triangle R M v‖ ≤ (M : ℝ) * (M + 1) / 2 * ‖v‖ := by
  induction M with
  | zero => simp [triangle]
  | succ M ih =>
    rw [triangle_succ, hR, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith

theorem norm_W_le (R : E →ₗ[ℝ] E) (hR : ∀ v, ‖R v‖ = ‖v‖) (M : ℕ) (v : E) :
    ‖W R M v‖ ≤ (M : ℝ) * ‖v‖ := by
  rw [W_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_triangle_le R hR M v) (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

theorem norm_pow_apply (R : E →ₗ[ℝ] E) (hR : ∀ v, ‖R v‖ = ‖v‖) (n : ℕ) (y : E) :
    ‖(R ^ n) y‖ = ‖y‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_step, hR, ih]

/-- The input to the next rotation has only linear growth on a difference. -/
theorem norm_group_le (R : E →ₗ[ℝ] E) (hR : ∀ v, ‖R v‖ = ‖v‖) (M : ℕ) (y : E) :
    ‖((M : ℝ) + 1) • (y - R y) + triangle R M (y - R y)‖ ≤
      2 * ((M : ℝ) + 1) * ‖y‖ := by
  rw [triangle_sub, smul_sub, sub_add_sub_cancel]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add le_rfl (norm_sum_le _ _)).trans_eq ?_
  simp only [norm_smul, Real.norm_of_nonneg (show 0 ≤ (M : ℝ) + 1 by positivity),
    norm_pow_apply R hR, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
  ring

/-- Moving through the outer power costs one error on the whole inner sum. -/
theorem triangle_commutator (R : E →ₗ[ℝ] E) (T : F →ₗ[ℝ] F) (K : E →ₗ[ℝ] F)
    (hR : ∀ v, ‖R v‖ = ‖v‖) (hT : ∀ v, ‖T v‖ = ‖v‖)
    {a : ℝ} (ha : 0 ≤ a) (hK : ∀ v, ‖K (R v) - T (K v)‖ ≤ a * ‖v‖)
    (M : ℕ) (y : E) :
    ‖K (triangle R M (y - R y)) - triangle T M (K (y - R y))‖ ≤
      (M : ℝ) * (M + 1) * a * ‖y‖ := by
  induction M with
  | zero => simp [triangle]
  | succ M ih =>
    let z := ((M : ℝ) + 1) • (y - R y) + triangle R M (y - R y)
    have hz : ‖K (R z) - T (K z)‖ ≤ a * (2 * ((M : ℝ) + 1) * ‖y‖) :=
      (hK z).trans (mul_le_mul_of_nonneg_left (norm_group_le R hR M y) ha)
    rw [triangle_succ, triangle_succ, Nat.cast_succ]
    rw [← sub_add_sub_cancel _ (T (K z)) _]
    refine (norm_add_le _ _).trans ?_
    rw [← map_sub, hT]
    dsimp only [z] at hz ⊢
    rw [map_add K, map_smul K] at hz ⊢
    rw [add_sub_add_left_eq_sub]
    refine (add_le_add hz ih).trans_eq ?_
    ring

/-- Normalization cancels one power of the truncation length. -/
theorem commutator_two (R : E →ₗ[ℝ] E) (T : F →ₗ[ℝ] F) (K : E →ₗ[ℝ] F)
    (hR : ∀ v, ‖R v‖ = ‖v‖) (hT : ∀ v, ‖T v‖ = ‖v‖)
    {a : ℝ} (ha : 0 ≤ a) (hK : ∀ v, ‖K (R v) - T (K v)‖ ≤ a * ‖v‖)
    (M : ℕ) (y : E) :
    ‖K (W R M (y - R y)) - W T M (K (y - R y))‖ ≤ 2 * (M : ℝ) * a * ‖y‖ := by
  rw [W_eq, W_eq, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := triangle_commutator R T K hR hT ha hK M y
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

/-- The bound with a uniform factor four also covers the empty sum. -/
theorem commutator (R : E →ₗ[ℝ] E) (T : F →ₗ[ℝ] F) (K : E →ₗ[ℝ] F)
    (hR : ∀ v, ‖R v‖ = ‖v‖) (hT : ∀ v, ‖T v‖ = ‖v‖)
    {a : ℝ} (ha : 0 ≤ a) (hK : ∀ v, ‖K (R v) - T (K v)‖ ≤ a * ‖v‖)
    (M : ℕ) (y : E) :
    ‖K (W R M (y - R y)) - W T M (K (y - R y))‖ ≤ 4 * (M : ℝ) * a * ‖y‖ := by
  refine (commutator_two R T K hR hT ha hK M y).trans ?_
  linarith [show 0 ≤ (M : ℝ) * a * ‖y‖ by positivity]

end Distinctions.Observer.RotationSum
