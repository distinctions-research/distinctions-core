module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Removing selection in the half-window experiment

Return_and_record.md §4, Theorem 2, also The Physics of a Record, §28 (p. 29).
We start with the finite ordering law:
the receiver can land in either half with equal weight, and its insertion
rank among source changes in that half is uniform. The small-time expansion
identifying these weights with the leading coefficient of a conditional
probability is an input to the algebra below.

Indices start at zero. A row counts source changes in the late half
(early, split, late). A column counts source changes *after* the receiver
(after both, between, before both).
-/

noncomputable section

namespace Distinctions.Emergence

open Matrix

/-- With `i` late source changes, an early receiver leaves `i,…,2` changes
after it. A late receiver leaves `0,…,i`. The shared boundary rank can occur
in either half, and both contributions count. -/
def insertionWeights : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (if i.val ≤ j.val then (1 / 2 : ℝ) / (3 - (i.val : ℝ)) else 0) +
    (if j.val ≤ i.val then (1 / 2 : ℝ) / ((i.val : ℝ) + 1) else 0)

/-- The ordering matrix A. -/
def halfWindow : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 12 : ℝ) • !![8, 2, 2; 3, 6, 3; 2, 2, 8]

theorem insertionWeights_eq : insertionWeights = halfWindow := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [insertionWeights, halfWindow] <;> norm_num

theorem halfWindow_stochastic (i : Fin 3) :
    (∀ j, 0 ≤ halfWindow i j) ∧ (∑ j, halfWindow i j) = 1 := by
  constructor
  · intro j
    fin_cases i <;> fin_cases j <;> norm_num [halfWindow, Matrix.smul_apply]
  · fin_cases i <;> norm_num [halfWindow, Matrix.smul_apply, Fin.sum_univ_succ]

/-- Explicit inverse, applied to the measured slopes. -/
def unmix : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • !![7, -2, -1; -3, 10, -3; -1, -2, 7]

theorem unmix_halfWindow : unmix * halfWindow = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unmix, halfWindow, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_succ]

theorem halfWindow_unmix : halfWindow * unmix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unmix, halfWindow, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_succ]

theorem unmix_iff (g q : Fin 3 → ℝ) :
    unmix *ᵥ g = q ↔ halfWindow *ᵥ q = g := by
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, halfWindow_unmix, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, unmix_halfWindow, Matrix.one_mulVec]

/-- Predicted slopes under the leading-order model. `C` is common to the
three experiments, `u,v` are the receiver rates outside and inside the
excursion, and `r` is the ratio of the two source rates. -/
def slopes (C u v r : ℝ) : Fin 3 → ℝ :=
  C • (halfWindow *ᵥ ![u, r * v, r ^ 2 * u])

/-- Divide the three-jump coefficient by the two-jump coefficient, after
cancelling the common positive ordered area of the source placements.
The unnormalized products come from inserting the receiver change last,
in the middle or first. -/
theorem normalize_products {R₀ a : ℝ} (h₀ : 0 < R₀) (ha : 0 < a)
    (R₁ b u v : ℝ) :
    (R₁ / (R₀ * a ^ 2)) • (halfWindow *ᵥ ![a ^ 2 * u, a * v * b, u * b ^ 2]) =
      slopes (R₁ / R₀) u v (b / a) := by
  unfold slopes
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul]
  apply congrArg (Matrix.mulVec halfWindow)
  funext i
  fin_cases i <;> simp <;> field_simp <;> ring_nf
  simp

theorem unmix_slopes (C u v r : ℝ) :
    unmix *ᵥ slopes C u v r = C • ![u, r * v, r ^ 2 * u] := by
  rw [unmix_iff, Matrix.mulVec_smul]
  rfl

private theorem halfWindow_const (s : ℝ) :
    halfWindow *ᵥ (fun _ => s) = (fun _ => s) := by
  funext i
  simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, (halfWindow_stochastic i).2]

/-- The raw slopes are constant exactly when neither rate responds. -/
theorem constant_iff {C u v r : ℝ} (hC : 0 < C) (hu : 0 < u) (hr : 0 < r) :
    (∃ s, slopes C u v r = fun _ => s) ↔ r = 1 ∧ v = u := by
  constructor
  · rintro ⟨s, hs⟩
    have h := (unmix_slopes C u v r).symm
    rw [hs, (unmix_iff _ _).mpr (halfWindow_const s)] at h
    have h₁ : C * (r * v) = C * u := (congrFun h 1).trans (congrFun h 0).symm
    have h₂ : C * (r ^ 2 * u) = C * u := (congrFun h 2).trans (congrFun h 0).symm
    have hr₂ : r ^ 2 = 1 := mul_right_cancel₀ hu.ne'
      ((mul_left_cancel₀ hC.ne' h₂).trans (one_mul u).symm)
    have hr₁ : r = 1 := by
      simpa [Real.sqrt_sq hr.le] using congrArg Real.sqrt hr₂
    exact ⟨hr₁, by simpa [hr₁] using mul_left_cancel₀ hC.ne' h₁⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨C * v, ?_⟩
    have hvec : ![v, (1 : ℝ) * v, (1 : ℝ) ^ 2 * v] = (fun _ => v) := by
      funext i
      fin_cases i <;> simp
    rw [slopes, hvec, halfWindow_const]
    rfl

/-- The two raw endpoint slopes can differ even for a constant receiver
rate `u = v`. The contrast does not depend on `v` at all. -/
theorem endpoint_contrast (C u v r : ℝ) :
    slopes C u v r 0 - slopes C u v r 2 = C * u * (1 - r ^ 2) / 2 := by
  simp [slopes, halfWindow, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- A false positive from the raw contrast whenever the source rate
responds to a receiver change but the receiver rate stays constant. -/
theorem raw_false_positive {C u r : ℝ} (hC : 0 < C) (hu : 0 < u)
    (hr : 0 < r) (hne : r ≠ 1) :
    slopes C u u r 0 ≠ slopes C u u r 2 := by
  rw [← sub_ne_zero, endpoint_contrast,
    show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hC.ne' hu.ne')
    (mul_ne_zero (sub_ne_zero.mpr hne.symm) (add_pos one_pos hr).ne')) two_ne_zero

/-- The selection factor cancels from the receiver ratio and the two
source rates enter only through their ratio. Here `g` can be any observed
slope vector satisfying the leading-order model. -/
theorem recover_ratios {C u v a b : ℝ} (hC : 0 < C) (hu : 0 < u)
    (ha : 0 < a) (hb : 0 < b) {g : Fin 3 → ℝ}
    (hg : g = slopes C u v (b / a)) :
    let q := unmix *ᵥ g
    q 1 / Real.sqrt (q 0 * q 2) = v / u ∧
    Real.sqrt (q 2 / q 0) = b / a := by
  rw [hg, unmix_slopes]
  set r := b / a
  have hr : 0 < r := div_pos hb ha
  change (C * (r * v)) / Real.sqrt (C * u * (C * (r ^ 2 * u))) = v / u ∧
    Real.sqrt (C * (r ^ 2 * u) / (C * u)) = r
  constructor
  · rw [show C * u * (C * (r ^ 2 * u)) = (C * r * u) ^ 2 by ring,
      Real.sqrt_sq (mul_pos (mul_pos hC hr) hu).le]
    field_simp; ring
  · rw [show C * (r ^ 2 * u) / (C * u) = r ^ 2 by field_simp; ring,
      Real.sqrt_sq hr.le]

/-- Equivalent decision criterion without roots or division.
With positive rates the unmixed middle weight is at geometric mean
precisely in the absence of a receiver response. -/
theorem no_response_iff {C u v r : ℝ} (hC : 0 < C) (hu : 0 < u)
    (hv : 0 < v) (hr : 0 < r) :
    let q := unmix *ᵥ slopes C u v r
    (q 1 ^ 2 = q 0 * q 2 ↔ v = u) := by
  rw [unmix_slopes]
  change ((C * (r * v)) ^ 2 = C * u * (C * (r ^ 2 * u)) ↔ v = u)
  rw [← sub_eq_zero, show (C * (r * v)) ^ 2 - C * u * (C * (r ^ 2 * u)) =
      ((C * r) ^ 2 * (v + u)) * (v - u) by ring]
  have hp := mul_pos (pow_pos (mul_pos hC hr) 2) (add_pos hv hu)
  simp [mul_eq_zero, hp.ne', sub_eq_zero]

end Distinctions.Emergence
