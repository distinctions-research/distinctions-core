module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Reading symmetric flags

Write each flag as a coordinate vector plus a common offset. A positive
bilinear measurement cannot improve on reading that coordinate. The upper
bound applies to any number of possible flags. The coordinate measurement
attains the same success on every flag.

All coordinates are real. The squared length of the unnormalized flags
is kept in the denominator of each probability. Turning a readout into
a reversible physical gate is a separate construction.
-/

noncomputable section
namespace Distinctions.Observer.FlagReadout

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- The coordinate shared by all flags before normalization. -/
def offset (m a : ℝ) := (Real.sqrt (1 + m * a) - 1) / m

theorem offset_nonneg {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) :
    0 ≤ offset m a := by
  apply div_nonneg _ hm.le
  apply sub_nonneg.mpr
  have h : 1 ≤ 1 + m * a := by nlinarith
  simpa using Real.sqrt_le_sqrt h

theorem offset_eq {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) :
    2 * offset m a + m * offset m a ^ 2 = a := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + m * a)
  unfold offset
  field_simp
  linear_combination m^2 * h

def axis (i : I) (k : I) : ℝ := if i = k then 1 else 0

def flag (t : ℝ) (i : I) : I → ℝ := axis i + t • (1 : I → ℝ)

omit [Nonempty I] in
theorem gram (t : ℝ) (i j : I) :
    ∑ k, flag t i k * flag t j k =
      (if i = j then 1 else 0) + 2 * t + Fintype.card I * t ^ 2 := by
  have h (k : I) : flag t i k * flag t j k =
      axis i k * axis j k + axis i k * t + axis j k * t + t ^ 2 := by
    simp [flag]
    ring
  simp_rw [h]
  simp [axis, sum_add_distrib, ite_mul, nsmul_eq_mul, eq_comm]
  ring

theorem overlap {a : ℝ} (ha : 0 ≤ a) (i j : I) :
    (∑ k, flag (offset (Fintype.card I) a) i k * flag (offset (Fintype.card I) a) j k)
      / (1 + a) = if i = j then 1 else a / (1 + a) := by
  rw [gram, add_assoc, offset_eq (by positivity) ha]
  split
  · exact div_self (by positivity)
  · rw [zero_add]

/-- A real positive operator valued measurement in bilinear form. -/
structure Readout (I : Type) [Fintype I] where
  M : I → (I → ℝ) → (I → ℝ) → ℝ
  left : ∀ i x y z (t : ℝ), M i (x + t • y) z = M i x z + t * M i y z
  right : ∀ i x y z (t : ℝ), M i x (y + t • z) = M i x y + t * M i x z
  pos : ∀ i x, 0 ≤ M i x x
  complete : ∀ x y, ∑ i, M i x y = ∑ k, x k * y k

def coordinate (I : Type) [Fintype I] : Readout I where
  M i x y := x i * y i
  left := by intros; simp; ring
  right := by intros; simp; ring
  pos := by intros; exact mul_self_nonneg _
  complete := by intros; rfl

omit [DecidableEq I] [Nonempty I] in
theorem split_bound (R : Readout I) (i : I) (x y : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    R.M i (x + t • y) (x + t • y) ≤ (1 + t) * (R.M i x x + t * R.M i y y) := by
  have h := R.pos i (x + (-1 : ℝ) • y)
  simp only [R.left, R.right] at h ⊢
  linear_combination t * h


omit [Nonempty I] in
theorem total (R : Readout I) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, R.M i (flag t i) (flag t i)) ≤ Fintype.card I * (1 + t) ^ 2 := by
  have h (i : I) : R.M i (axis i) (axis i) ≤ 1 := by
    have u := single_le_sum (s := univ) (f := fun j => R.M j (axis i) (axis i))
      (fun j _ => R.pos j _) (mem_univ i)
    rw [R.complete] at u
    simpa [axis, ite_mul] using u
  calc
    _ ≤ ∑ i, (1 + t) * (1 + t * R.M i 1 1) := by
      apply sum_le_sum
      intro i _
      exact (split_bound R i (axis i) 1 ht).trans
        (mul_le_mul_of_nonneg_left (add_le_add (h i) le_rfl) (by positivity))
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, R.complete]
      simp
      ring

/-- Probability of correctly reading flag i. -/
def success (R : Readout I) (a : ℝ) (i : I) : ℝ :=
  let v := flag (offset (Fintype.card I) a) i
  R.M i v v / (1 + a)

/-- Probability of success with a uniformly chosen flag. -/
def mean (R : Readout I) (a : ℝ) : ℝ := (∑ i, success R a i) / Fintype.card I

def optimum (m a : ℝ) : ℝ :=
  ((m - 1 + Real.sqrt (1 + m * a)) / m) ^ 2 / (1 + a)

theorem optimum_eq {m a : ℝ} (hm : 0 < m) :
    optimum m a = (1 + offset m a) ^ 2 / (1 + a) := by
  unfold optimum offset
  congr 2
  field_simp
  ring

theorem upper (R : Readout I) {a : ℝ} (ha : 0 ≤ a) :
    mean R a ≤ optimum (Fintype.card I) a := by
  have hm : 0 < (Fintype.card I : ℝ) := by positivity
  rw [mean, optimum_eq hm, div_le_iff₀ hm]
  simp only [success]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [mul_comm _ (Fintype.card I : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (total R (offset_nonneg hm ha)) (by positivity)

theorem attained (a : ℝ) (i : I) :
    success (coordinate I) a i = optimum (Fintype.card I) a := by
  rw [optimum_eq (by positivity)]
  simp [success, flag, axis, coordinate, sq]

theorem average_attained (a : ℝ) :
    mean (coordinate I) a = optimum (Fintype.card I) a := by
  rw [mean]
  simp_rw [attained]
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem worst (R : Readout I) {a : ℝ} (ha : 0 ≤ a) :
    ∃ i, success R a i ≤ optimum (Fintype.card I) a := by
  by_contra! h
  have u := sum_lt_sum_of_nonempty (univ_nonempty (α := I)) (fun i _ => h i)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at u
  exact (not_lt_of_ge (upper R ha)) ((lt_div_iff₀ (by positivity)).mpr u)


/-- The residual weight when a successful flag reading removes fraction
`1 - a²`. This model assumes that conversion factor. -/
def residual (R : Readout I) (a : ℝ) := 1 - (1 - a ^ 2) * mean R a

def minimumWeight (m a : ℝ) :=
  1 - (1 - a) * ((m - 1 + Real.sqrt (1 + m * a)) / m) ^ 2

theorem minimum_eq (m : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    minimumWeight m a = 1 - (1 - a ^ 2) * optimum m a := by
  unfold minimumWeight optimum
  rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring, mul_assoc,
    mul_div_cancel₀ _ (by positivity : 1 + a ≠ 0)]

theorem residual_bound (R : Readout I) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    minimumWeight (Fintype.card I) a ≤ residual R a := by
  rw [minimum_eq _ ha, residual]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (upper R ha) (by nlinarith)) _

theorem residual_attained {a : ℝ} (ha : 0 ≤ a) :
    residual (coordinate I) a = minimumWeight (Fintype.card I) a := by
  rw [residual, average_attained, minimum_eq _ ha]

theorem three_flags :
    minimumWeight 3 (2/3) = (20 - 4 * Real.sqrt 3) / 27 := by
  unfold minimumWeight
  rw [show (1 : ℝ) + 3 * (2/3) = 3 by norm_num]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  linear_combination (-1/27) * h

end Distinctions.Observer.FlagReadout
