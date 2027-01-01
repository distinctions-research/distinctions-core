module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# How much must a decoder lose on the unused input?

A decoder sees one of p unit columns zᵢ. The good component gᵢ is the
projection onto the subspace with the required pure endpoint. The endpoint
rays have pairwise overlap 1/2. All other degrees of freedom may vary with i.

The squared length of the column sum measures how much of the input is
common across labels. We bound the error by completing squares separately
on the common component and on its orthogonal complement. All vectors live
in a real inner product space, which can also be a complex space viewed
over the reals.
-/

noncomputable section

namespace Distinctions.Observer.VirtualTest

open Finset
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The good components need only satisfy this pairwise inequality. -/
def HalfOverlap (g : ι → E) : Prop :=
  ∀ i j, i ≠ j → 4 * ⟪g i, g j⟫ ≤ ‖g i‖ ^ 2 + ‖g j‖ ^ 2

omit [Fintype ι] in
/-- For pure endpoint rays with pairwise overlap 1/2, the other factors
may be arbitrary. Here their real Gram matrix is represented by r. -/
theorem of_residuals {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ι → E) (r : ι → F) (hn : ∀ i, ‖g i‖ = ‖r i‖)
    (h : ∀ i j, i ≠ j → 2 * ⟪g i, g j⟫ = ⟪r i, r j⟫) : HalfOverlap g := by
  intro i j hij
  have hh := sq_nonneg ‖r i - r j‖
  rw [norm_sub_sq_real] at hh
  rw [hn i, hn j]
  linarith [h i j hij]

/-- Sum the pair constraints, keeping the diagonal term at its full value. -/
theorem common_bound (g : ι → E) (h : HalfOverlap g) :
    2 * ‖∑ i, g i‖ ^ 2 ≤ (Fintype.card ι + 1 : ℝ) * ∑ i, ‖g i‖ ^ 2 := by
  classical
  have hp (i j : ι) : 4 * ⟪g i, g j⟫ ≤
      ‖g i‖ ^ 2 + ‖g j‖ ^ 2 + (if i = j then 2 * ‖g i‖ ^ 2 else 0) := by
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      linarith
    · rw [if_neg he, add_zero]
      exact h i j he
  have ht := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hp i j
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
    mem_univ, if_true, ← mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq] at ht
  linarith

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of the variation about the mean. No division by the
number of labels is needed. -/
theorem variance (x : ι → E) :
    ‖∑ i, x i‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖x i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ x) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) (fun i => ‖x i‖)

private theorem expand (a b : ℝ) (x y : E) :
    ‖a • x - b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 - 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  ring

/-- Diagonalize the two quadratic forms at the optimal relative scale. -/
theorem angular_remainder (p u G B C W : ℝ) (hs : u ^ 2 = p + 1) :
    p * (p-1) * u * (u+1) * (2*p*(p-G) - (p-1-u)^2) =
      (p-1) * ((2*p)^2 * B - 2 * (2*p) * (u*(u+1)) * C + (u*(u+1))^2 * W) +
      u * (p * ((2*p)^2 * G - 2 * (2*p) * ((p-1)*(u+1)) * G + p * ((p-1)*(u+1))^2) -
        ((2*p)^2 * B - 2 * (2*p) * ((p-1)*(u+1)) * C + ((p-1)*(u+1))^2 * W)) +
      2*p^2*(p-1-u) * ((p+1)*G-2*B) +
      (u+1)^2 * (p-1) * u * (p-1-u) * (W-p*(p-1)) := by
  rw [show p = u^2 - 1 by linarith]
  ring

/-- Unnormalized variance. It vanishes for a constant family. -/
def spread (p : ℝ) (x : ι → E) : ℝ := p * ∑ i, ‖x i‖ ^ 2 - ‖∑ i, x i‖ ^ 2

/-- Shortfall in the maximum possible common component. -/
def slack (p : ℝ) (g : ι → E) : ℝ :=
  (p + 1) * ∑ i, ‖g i‖ ^ 2 - 2 * ‖∑ i, g i‖ ^ 2

/-- The shortfall is exactly the spread of the unnormalized residual records
when their Gram entries factor through the endpoint overlaps. -/
theorem slack_eq_spread {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : ι → E) (r : ι → F) (hn : ∀ i, ‖g i‖ = ‖r i‖)
    (h : ∀ i j, i ≠ j → 2 * ⟪g i, g j⟫ = ⟪r i, r j⟫) (p : ℝ) :
    slack p g = spread p r := by
  classical
  have he (i j : ι) : 2 * ⟪g i, g j⟫ = ⟪r i, r j⟫ + if i = j then ‖r i‖ ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, two_mul]
    · rw [if_neg hij, add_zero, h i j hij]
  have ht := congrArg (fun f : ι → ι → ℝ => ∑ i, ∑ j, f i j) (funext fun i => funext (he i))
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum, ← inner_sum,
    ← sum_inner, real_inner_self_eq_norm_sq] at ht
  simp only [slack, spread, hn]
  linarith

/-- Exact stability identity. The last summand is the correction for a change
in input dispersion. The other three summands are nonnegative for p ≥ 3
under the half-overlap condition. -/
theorem stability (z g : ι → E) {p u : ℝ} (hp : p = Fintype.card ι) (hs : u^2 = p+1)
    (hz : ∀ i, ‖z i‖ = 1) (hg : ∀ i, ⟪g i, z i⟫ = ‖g i‖ ^ 2) :
    p * (p-1) * u * (u+1) * (2*p*(∑ i, ‖z i - g i‖ ^ 2) - (p-1-u)^2) =
      (p-1) * ‖(2*p) • (∑ i, g i) - (u*(u+1)) • (∑ i, z i)‖ ^ 2 +
      u * spread p (fun i => (2*p) • g i - ((p-1)*(u+1)) • z i) +
      2*p^2*(p-1-u) * slack p g +
      (u+1)^2 * (p-1) * u * (p-1-u) * (‖∑ i, z i‖ ^ 2 - p*(p-1)) := by
  have he (i : ι) : ‖z i - g i‖ ^ 2 = 1 - ‖g i‖ ^ 2 := by
    rw [norm_sub_sq_real, hz, real_inner_comm, hg]
    ring
  simp only [he, spread, slack, sum_sub_distrib, ← Finset.smul_sum, expand, hg, hz,
    one_pow, mul_one, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hp]
  exact angular_remainder p u _ _ _ _ hs

/-- Any extra common input weight or spread in the residual record
contributes to the excess error. The input term is signed. -/
theorem robust_bound (z g : ι → E) {p u : ℝ} (hp : p = Fintype.card ι)
    (h3 : 3 ≤ p) (hu : 0 ≤ u) (hs : u^2 = p+1)
    (hz : ∀ i, ‖z i‖ = 1) (hg : ∀ i, ⟪g i, z i⟫ = ‖g i‖ ^ 2) :
    2*p^2*(p-1-u) * slack p g +
      (u+1)^2 * (p-1) * u * (p-1-u) * (‖∑ i, z i‖ ^ 2 - p*(p-1)) ≤
    p * (p-1) * u * (u+1) * (2*p*(∑ i, ‖z i - g i‖ ^ 2) - (p-1-u)^2) := by
  rw [stability z g hp hs hz hg]
  have hv (x : ι → E) : 0 ≤ spread p x := by
    rw [spread, hp]
    exact sub_nonneg.mpr (variance x)
  exact add_le_add (le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hu (hv _)))) le_rfl

/-- Squared error on the virtual test. A lower bound on the common
component suffices. -/
theorem error_bound (z g : ι → E) {p : ℝ} (hp : p = Fintype.card ι) (h3 : 3 ≤ p)
    (hz : ∀ i, ‖z i‖ = 1) (hs : p * (p-1) ≤ ‖∑ i, z i‖ ^ 2)
    (hg : ∀ i, ⟪g i, z i⟫ = ‖g i‖ ^ 2) (ho : HalfOverlap g) :
    (p - 1 - √(p+1)) ^ 2 ≤ 2 * p * ∑ i, ‖z i - g i‖ ^ 2 := by
  let u := √(p+1)
  have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have he : u^2 = p+1 := Real.sq_sqrt (by linarith)
  have hd : 0 ≤ p - 1 - u := by nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ p by linarith)]
  have hm : 0 < p - 1 := by linarith
  have hb : 0 ≤ slack p g := by
    rw [slack, hp]
    exact sub_nonneg.mpr (common_bound g ho)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < p * (p-1) * u * (u+1) by positivity)
  exact le_trans (add_nonneg (mul_nonneg (by positivity) hb)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hs))) (robust_bound z g hp h3 hu.le he hz hg)

/-- Per-class mean squared error. -/
def risk (p : ℝ) (z g : ι → E) : ℝ := (∑ i, ‖z i - g i‖ ^ 2) / p

/-- Cost of a residual record. The normalized spread is the mean squared
distance of the unnormalized residuals to their mean. A change in input
dispersion is allowed, with its sign retained. -/
theorem record_cost {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (z g : ι → E) (r : ι → F) {p u : ℝ} (hp : p = Fintype.card ι)
    (h3 : 3 ≤ p) (hu : 0 < u) (hs : u^2 = p+1)
    (hz : ∀ i, ‖z i‖ = 1) (hg : ∀ i, ⟪g i, z i⟫ = ‖g i‖ ^ 2)
    (hn : ∀ i, ‖g i‖ = ‖r i‖) (h : ∀ i j, i ≠ j → 2 * ⟪g i, g j⟫ = ⟪r i, r j⟫) :
    (p-1-u)^2 / (2*p^2) +
      p * (p-1-u) / ((p-1)*u*(u+1)) * (spread p r / p^2) +
      (u+1) * (p-1-u) / (2*p) * (1/p - spread p z / p^2) ≤ risk p z g := by
  have hb := robust_bound z g hp h3 hu.le hs hz hg
  rw [slack_eq_spread g r hn h] at hb
  have hm : 0 < p - 1 := by linarith
  have he : spread p z = p*p - ‖∑ i, z i‖ ^ 2 := by simp [spread, hz, ← hp]
  rw [he, risk]
  have hp0 : 0 < p := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*p^3*(p-1)*u*(u+1) by positivity)
  convert sub_nonneg.mpr hb using 1
  field_simp
  ring

end Distinctions.Observer.VirtualTest
