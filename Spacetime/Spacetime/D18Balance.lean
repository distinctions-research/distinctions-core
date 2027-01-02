module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Loss of an optimized record under a quadratic penalty.
All frequencies in this file are strictly positive. Take the orthogonal
complement of the nullspace first. Weights need not sum to one. -/
namespace Compose18.Balance
noncomputable section
open Finset

def score (x s f : ℝ) : ℝ := 2*f - (x+s)*f^2
def answer (x s : ℝ) : ℝ := 1/(x+s)
def d (x s : ℝ) : ℝ := s/(x*(x+s))
def a (x s : ℝ) : ℝ := s^2/(x*(x+s)^2)
def b (x s : ℝ) : ℝ := s/(x+s)^2

theorem square {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (f : ℝ) :
    score x s f = answer x s - (x+s)*(f-answer x s)^2 := by
  unfold score answer
  field_simp
  ring

theorem optimum {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (f : ℝ) :
    score x s f ≤ score x s (answer x s) := by
  rw [square hx hs, square hx hs (answer x s), sub_self, zero_pow (by decide), mul_zero]
  exact sub_le_sub_left (by positivity) _

theorem interpretation {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    (score x 0 (answer x 0) - score x s (answer x s) = d x s) ∧
    (x * (answer x 0 - answer x s)^2 = a x s) ∧
    (s * (answer x s)^2 = b x s) := by
  unfold score answer d a b
  rw [add_zero]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp

theorem decomp {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    d x s = a x s + b x s := by
  unfold d a b
  field_simp
  ring

theorem step_kernel {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    d x s + b x s / 2 ≤ d x (2*s) ∧ d x (2*s) ≤ 2*d x s - a x s := by
  unfold d a b
  constructor
  · field_simp
    linarith only [show 0 ≤ x^2 by positivity]
  · field_simp
    linarith only [show 0 ≤ x*s by positivity]

variable {I : Type*} [Fintype I]

def D (w x : I → ℝ) (s : ℝ) : ℝ := ∑ i, w i * d (x i) s
def A (w x : I → ℝ) (s : ℝ) : ℝ := ∑ i, w i * a (x i) s
def B (w x : I → ℝ) (s : ℝ) : ℝ := ∑ i, w i * b (x i) s
def aboveZero (w x : I → ℝ) (s : ℝ) : ℝ := ∑ i, if x i ≤ s then w i else 0
def window (w x : I → ℝ) (s R : ℝ) : ℝ :=
  ∑ i, if s/R ≤ x i ∧ x i ≤ R*s then w i else 0

theorem decomposition (w x : I → ℝ) (hx : ∀ i, 0 < x i) {s : ℝ} (hs : 0 < s) :
    D w x s = A w x s + B w x s := by
  unfold D A B
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [decomp (hx i) hs, mul_add]

theorem penalty_gap (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    {s g : ℝ} (hs : 0 < s) (hg : ∀ i, g ≤ x i) :
    g * A w x s ≤ s * B w x s := by
  unfold A B
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := hx i
  have hwi := hw i
  have ha : 0 ≤ w i * a (x i) s := by unfold a; positivity
  calc
    _ ≤ x i * (w i * a (x i) s) := mul_le_mul_of_nonneg_right (hg i) ha
    _ = _ := by unfold a b; field_simp

theorem balance_gap (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    {s g ε : ℝ} (hs : 0 < s) (hg : ∀ i, g ≤ x i) (hg0 : 0 ≤ g)
    (hD : 0 < D w x s) (ha : ε * D w x s ≤ A w x s) :
    ε*g ≤ (1-ε)*s := by
  apply le_of_mul_le_mul_right _ hD
  linarith only [penalty_gap w x hw hx hs hg,
    congrArg (fun y : ℝ => s*y) (decomposition w x hx hs),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ g+s by positivity)]

theorem balanced_step (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    {s ε : ℝ} (hs : 0 < s)
    (ha : ε * D w x s ≤ A w x s) (hb : ε * D w x s ≤ B w x s) :
    (1 + ε/2)*D w x s ≤ D w x (2*s) ∧ D w x (2*s) ≤ (2-ε)*D w x s := by
  have lo : D w x s + B w x s / 2 ≤ D w x (2*s) := by
    unfold D B
    rw [sum_div, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (step_kernel (hx i) hs).1 (hw i)]
  have hi : D w x (2*s) ≤ 2 * D w x s - A w x s := by
    unfold D A
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (step_kernel (hx i) hs).2 (hw i)]
  constructor <;> linarith

theorem upper_count (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    {s : ℝ} (hs : 0 < s) : aboveZero w x s ≤ 2*s * D w x s := by
  unfold aboveZero D
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := hx i
  have hwi := hw i
  by_cases h : x i ≤ s
  · rw [ite_eq_left h]
    have k : 1 ≤ 2*s * d (x i) s := by
      unfold d
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h hi.le, mul_le_mul_of_nonneg_left h hs.le]
    linarith only [mul_le_mul_of_nonneg_left k hwi]
  · rw [ite_eq_right h]
    unfold d
    positivity

theorem band_kernel {x s R : ℝ} (hx : 0 < x) (hs : 0 < s) (hR : 0 < R) :
    d x s ≤ 2*d x (s/R) + (R/s) * (if s/R ≤ x ∧ x ≤ R*s then 1 else 0)
      + (2/R)*d x (R*s) := by
  have hp : 0 ≤ d x (s/R) := by unfold d; positivity
  have hq : 0 ≤ d x (R*s) := by unfold d; positivity
  by_cases h₁ : s/R ≤ x
  · by_cases h₂ : x ≤ R*s
    · rw [ite_eq_left ⟨h₁,h₂⟩, mul_one]
      have k : d x s ≤ R/s := by
        unfold d
        rw [div_le_div_iff₀ (by positivity) hs]
        linarith only [mul_le_mul_of_nonneg_right (div_le_iff₀ hR |>.mp h₁) hs.le,
          show 0 ≤ x^2 * R by positivity]
      linarith only [k, hp, mul_nonneg (show 0 ≤ 2/R by positivity) hq]
    · rw [ite_eq_right (show ¬ (s/R ≤ x ∧ x ≤ R*s) from fun h => h₂ h.2), mul_zero]
      apply le_add_of_nonneg_of_le (by positivity)
      unfold d
      field_simp
      linarith only [not_le.mp h₂, hs]
  · rw [ite_eq_right (show ¬ (s/R ≤ x ∧ x ≤ R*s) from fun h => h₁ h.1), mul_zero, add_zero]
    apply le_add_of_le_of_nonneg _ (by positivity)
    unfold d
    field_simp
    linarith only [(lt_div_iff₀ hR).mp (not_le.mp h₁), hx]

theorem band (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    D w x s ≤ 2 * D w x (s/R) + R/s * window w x s R + 2/R * D w x (R*s) := by
  unfold D window
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (band_kernel (hx i) hs hR) (hw i)
  by_cases q : s/R ≤ x i ∧ x i ≤ R*s
  · rw [ite_eq_left q] at h ⊢
    linarith only [h]
  · rw [ite_eq_right q] at h ⊢
    linarith only [h]

theorem lower_window (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < x i)
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (lo : 8 * D w x (s/R) ≤ D w x s) (hi : 8 * D w x (R*s) ≤ R * D w x s) :
    s * D w x s ≤ 2*R * window w x s R := by
  have h := band w x hw hx hs hR
  have h1 : 8/R * D w x (R*s) ≤ D w x s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    linarith only [hi]
  have step : D w x s ≤ 2 * (R/s) * window w x s R := by
    rw [show 8/R = 4*(2/R) by ring] at h1
    linarith only [h, lo, h1]
  have fin := mul_le_mul_of_nonneg_left step hs.le
  field_simp at fin
  linarith only [fin]

#print axioms upper_count
#print axioms band_kernel
#print axioms band
#print axioms lower_window

#print axioms square
#print axioms optimum
#print axioms interpretation
#print axioms decomp
#print axioms step_kernel
#print axioms decomposition
#print axioms penalty_gap
#print axioms balance_gap
#print axioms balanced_step
end
end Compose18.Balance
