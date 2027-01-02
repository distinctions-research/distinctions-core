module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Counting low modes via the rate derivative kernel. The variable R scales
the rate; the eigenvalue threshold therefore scales by R². -/
namespace Join17.Slope
noncomputable section
open Finset

def kernel (s x : ℝ) : ℝ := 2*s / (s^2+x)^2

theorem near {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (small : x ≤ s^2) :
    1 ≤ 2*s^3*kernel s x := by
  unfold kernel
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have e := pow_le_pow_left₀ (show 0 ≤ s^2+x by positivity)
    (show s^2+x ≤ 2*s^2 by linarith) 2
  linarith only [e]

theorem peak {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    s^3 * kernel s x ≤ 2 := by
  unfold kernel
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  have e := pow_le_pow_left₀ (sq_nonneg s)
    (show s^2 ≤ s^2+x by linarith) 2
  linarith only [e]

theorem far {s x R : ℝ} (hs : 0 < s) (hr : 0 < R) (hx : 0 ≤ x)
    (large : (R*s)^2 ≤ x) : R * kernel s x ≤ 4 * kernel (R*s) x := by
  have e := pow_le_pow_left₀ (show 0 ≤ (R*s)^2+x by positivity)
    (show (R*s)^2+x ≤ 2*(s^2+x) by linarith only [large, sq_nonneg s]) 2
  unfold kernel
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ 2*R*s by positivity)]

variable {I : Type*} [Fintype I]
def slope (w x : I → ℝ) (s : ℝ) := ∑ i, w i * kernel s (x i)
def low (w x : I → ℝ) (s : ℝ) := ∑ i, if x i ≤ s^2 then w i else 0

theorem upperCount (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s : ℝ} (hs : 0 < s) : low w x s ≤ 2*s^3*slope w x s := by
  rw [low, slope, mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  by_cases small : x i ≤ s^2
  · rw [ite_eq_left small]
    linarith only [mul_le_mul_of_nonneg_left (near hs (hx i) small) (hw i)]
  · rw [ite_eq_right small]
    have hki : 0 ≤ kernel s (x i) := by unfold kernel; positivity
    exact mul_nonneg (by positivity) (mul_nonneg (hw i) hki)

theorem split (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s R : ℝ} (hs : 0 < s) (hr : 0 < R) :
    R*s^3*slope w x s ≤ 2*R*low w x (R*s) + 4*s^3*slope w x (R*s) := by
  rw [low, slope, slope, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  by_cases small : x i ≤ (R*s)^2
  · rw [ite_eq_left small]
    apply le_add_of_le_of_nonneg
    · linarith only [mul_le_mul_of_nonneg_left (peak hs (hx i))
        (mul_nonneg hr.le (hw i))]
    · have hk : 0 ≤ kernel (R*s) (x i) := by unfold kernel; positivity
      exact mul_nonneg (by positivity) (mul_nonneg (hw i) hk)
  · rw [ite_eq_right small, mul_zero, zero_add]
    linarith only [mul_le_mul_of_nonneg_left (far hs hr (hx i) (not_le.mp small).le)
      (mul_nonneg (pow_nonneg hs.le 3) (hw i))]

theorem lowerCount (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    {s R c C : ℝ} (hs : 0 < s) (hr : 0 < R)
    (lo : c ≤ slope w x s) (hi : slope w x (R*s) ≤ C) (budget : 8*C ≤ R*c) :
    c*s^3 ≤ 4*low w x (R*s) := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [split w x hw hx hs hr,
    mul_le_mul_of_nonneg_left lo (show 0 ≤ R*s^3 by positivity),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ s^3 by positivity),
    mul_le_mul_of_nonneg_left budget (show 0 ≤ s^3 by positivity)]

#print axioms far
#print axioms upperCount
#print axioms split
#print axioms lowerCount
end
end Join17.Slope
