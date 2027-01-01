module

public import Distinctions.Observer.PreservedTest
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite survival bound from alternating negative answers

Alternate the complements of two sharp questions P and J, starting in
the negative sector of J. Each round subtracts a P component followed
by its J complement. We collect the P components before estimating the
output. Their sum has norm at most the square root of the round count
on the unit ball. The proof needs neither eigenvectors nor a minimum
angle between the two negative sectors.
-/

noncomputable section

namespace Distinctions.Observer.Alternating

open Finset PreservedTest
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Keep a negative answer, without normalizing. -/
def reject (P : E →ₗ[ℝ] E) (x : E) : E := x - P x

variable (P J : E →ₗ[ℝ] E)

def path (y : E) (n : ℕ) : E := (reject J ∘ reject P)^[n] y

/-- Sum the removed P components in their original space. -/
def bundle (y : E) (n : ℕ) : E := ∑ j ∈ range n, P (path P J y j)

theorem path_succ (y : E) (n : ℕ) :
    path P J y (n+1) = reject J (reject P (path P J y n)) := by
  rw [path, Function.iterate_succ_apply']
  rfl

theorem rejected {y : E} (hj : Sharp J) (hy : J y = 0) (n : ℕ) :
    J (path P J y n) = 0 := by
  cases n with
  | zero => exact hy
  | succ n => rw [path_succ, reject, map_sub, hj.idem, sub_self]

theorem bundle_range (hp : Sharp P) (y : E) (n : ℕ) :
    P (bundle P J y n) = bundle P J y n := by
  simp only [bundle, map_sum, hp.idem]

theorem decomposition {y : E} (hj : Sharp J) (hy : J y = 0) (n : ℕ) :
    y = path P J y n + (bundle P J y n - J (bundle P J y n)) := by
  induction n with
  | zero => simp [bundle, path]
  | succ n ih =>
    have hb : bundle P J y (n+1) = bundle P J y n + P (path P J y n) := sum_range_succ _ _
    rw [path_succ, hb, map_add]
    simp only [reject, map_sub, rejected P J hj hy]
    conv_lhs => rw [ih]
    abel

theorem energy (hp : Sharp P) (hj : Sharp J) (y : E) (n : ℕ) :
    ‖path P J y n‖ ^ 2 + ∑ j ∈ range n, ‖P (path P J y j)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path_succ, sum_range_succ, reject]
    have ht : ‖P (path P J y n)‖ ^ 2 + ‖reject P (path P J y n)‖ ^ 2 =
        ‖path P J y n‖ ^ 2 := hp.split _
    linarith [hj.split (reject P (path P J y n)), sq_nonneg ‖J (reject P (path P J y n))‖]

theorem bundle_bound (hp : Sharp P) (hj : Sharp J) {y : E} (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖bundle P J y n‖ ≤ √(n : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hc := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ)) (fun j => ‖P (path P J y j)‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  refine hc.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_)
  nlinarith [energy P J hp hj y n, sq_nonneg ‖path P J y n‖, norm_nonneg y]

variable {K : E →ₗ[ℝ] F} {a : ℝ}

/-- Output-side test and a bound on the intertwining defect. -/
structure Tracks (K : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (a : ℝ) : Prop where
  bound : ∃ T : F →ₗ[ℝ] F, T.IsSymmetric ∧ (∀ v, ‖T v‖ ≤ ‖v‖) ∧
    ∀ x, ‖K (P x) - T (K x)‖ ≤ a * ‖x‖

omit [InnerProductSpace ℝ F] in
theorem norm_via (x y : F) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa using norm_add_le (x-y) y

theorem track_norm (h : Tracks K P a) (x : E) :
    ‖K (P x)‖ ≤ ‖K x‖ + a * ‖x‖ := by
  obtain ⟨T, _, ht, hc⟩ := h.bound
  exact (norm_via _ (T (K x))).trans (by linarith [hc x, ht (K x)])

/-- The second output test only enters a symmetric pairing. It may be
a linear combination of available tests with norm larger than one. -/
structure Paired (K : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (a : ℝ) : Prop where
  bound : ∃ T : F →ₗ[ℝ] F, T.IsSymmetric ∧
    ∀ x, ‖K (P x) - T (K x)‖ ≤ a * ‖x‖

theorem paired (h : Tracks K P a) : Paired K P a := by
  obtain ⟨T, hs, _, he⟩ := h.bound
  exact ⟨T, hs, he⟩

/-- Moving a question across both sides of an inner product costs
at most two intertwining defects. -/
theorem move_test (h : Paired K P a) (ha : 0 ≤ a) (hk : ∀ x, ‖K x‖ ≤ ‖x‖)
    {y : E} (hy : ‖y‖ ≤ 1) (b : E) :
    |⟪K y, K (P b)⟫| ≤ (‖K (P y)‖ + 2*a) * ‖b‖ := by
  obtain ⟨T, hs, hc⟩ := h.bound
  have hm : ‖T (K y)‖ ≤ ‖K (P y)‖ + a := by
    have ht := norm_via (T (K y)) (K (P y))
    rw [norm_sub_rev] at ht
    linarith [hc y, mul_le_of_le_one_right ha hy]
  have he : ⟪K y, K (P b)⟫ = ⟪K y, K (P b) - T (K b)⟫ + ⟪T (K y), K b⟫ := by
    rw [inner_sub_right, hs, sub_add_cancel]
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  have he₁ := mul_le_mul ((hk y).trans hy) (hc b) (norm_nonneg _) zero_le_one
  have he₂ := mul_le_mul hm (hk b) (norm_nonneg _) (by positivity)
  linarith

/-- The bound is uniform over the number of sectors and the sizes of
the positive angles. A single pair of tests and one input are enough. -/
theorem paired_bound {q : ℝ} (hq : 0 ≤ q) (hp : Sharp P) (hj : Sharp J) (ha : 0 ≤ a)
    (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (hP : Tracks K P a) (hJ : Paired K J q)
    {y : E} (hy : ‖y‖ ≤ 1) (hz : J y = 0) (n : ℕ) :
    ‖K y‖ ^ 2 ≤ ‖K y‖ * ‖path P J y n‖ + (‖K (P y)‖ + 2*a + 2*q) * √(n : ℝ) := by
  let b := bundle P J y n
  have hb : ‖b‖ ≤ √(n : ℝ) := bundle_bound P J hp hj hy n
  have h₁ := move_test P (paired P hP) ha hk hy b
  have h₂ := move_test J hJ hq hk hy b
  rw [show P b = b from bundle_range P J hp y n] at h₁
  rw [hz, map_zero, norm_zero] at h₂
  have ht := (abs_real_inner_le_norm (K y) (K (path P J y n))).trans
    (mul_le_mul_of_nonneg_left (hk _) (norm_nonneg _))
  have he : ‖K y‖ ^ 2 =
      ⟪K y, K (path P J y n)⟫ + (⟪K y, K b⟫ - ⟪K y, K (J b)⟫) := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_right, ← inner_add_right, ← map_sub,
      ← map_add, ← decomposition P J hj hz n]
  linarith [(abs_le.mp ht).2, (abs_le.mp h₁).2, (abs_le.mp h₂).1,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ ‖K (P y)‖ + 2*a + 2*q by positivity)]

theorem finite_bound (hp : Sharp P) (hj : Sharp J) (ha : 0 ≤ a)
    (hk : ∀ x, ‖K x‖ ≤ ‖x‖) (hP : Tracks K P a) (hJ : Tracks K J a)
    {y : E} (hy : ‖y‖ ≤ 1) (hz : J y = 0) (n : ℕ) :
    ‖K y‖ ^ 2 ≤ ‖K y‖ * ‖path P J y n‖ + (‖K (P y)‖ + 4*a) * √(n : ℝ) := by
  refine (paired_bound P J ha hp hj ha hk hP (paired J hJ) hy hz n).trans_eq ?_
  ring

end Distinctions.Observer.Alternating
