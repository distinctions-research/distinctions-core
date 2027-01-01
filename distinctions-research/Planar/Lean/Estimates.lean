module

public import EntropyFrame
public import Moments

@[expose] public section

/-! Apply the planar moment bounds to entropy, first keeping log 2, then
using rational coefficients to certify the concentration inequalities. -/
namespace Distinctions
open Finset

variable {ι : Type} [Fintype ι]
private theorem entropy_core (a b : ι → ℝ) (hu : ∀ i, (a i)^2+(b i)^2=1)
    (ho : (∑ i, a i*b i)=0) (hs : (∑ i, a i)^2 + (∑ i, b i)^2 ≤ 1)
    {m t : ℝ} (hm : m = (Fintype.card ι : ℝ)) (ht : t = ∑ i, (b i)^2) :
    Real.log 2*t*(m-t) - (1-Real.log 2)*min t (1/8) +
      113/2000 * (∑ i, ∑ j,(a i*a j+b i*b j)^2*(1-(a i*a j+b i*b j)^2)) ≤ entropy a b ∧
    0 ≤ (∑ i, ∑ j,(a i*a j+b i*b j)^2*(1-(a i*a j+b i*b j)^2)) := by
  have W : 0 ≤ (∑ i, ∑ j,(a i*a j+b i*b j)^2*(1-(a i*a j+b i*b j)^2)) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) ?_
    have h : (a i^2 + b i^2)*(a j^2 + b j^2) = 1 := by rw [hu i,hu j,one_mul]
    linarith only [h, sq_nonneg (a i*b j - b i*a j)]
  refine ⟨?_,W⟩
  have h := entropy_lower a b hu
  rw [second_moment a b hu ho hm ht] at h
  have hc := mul_le_mul_of_nonneg_left (third_moment a b hu hs ht)
    (show 0 ≤ 1-Real.log 2 by linarith [Real.log_two_lt_d9])
  have hw := mul_nonneg (show 0 ≤ 3/4 - Real.log 2 - 113/2000 by linarith [Real.log_two_lt_d9]) W
  linarith only [h,hc,hw]

theorem entropy_linear (a b : ι → ℝ) (hu : ∀ i, (a i)^2+(b i)^2=1)
    (ho : (∑ i, a i*b i)=0) (hs : (∑ i, a i)^2 + (∑ i, b i)^2 ≤ 1)
    {m t : ℝ} (hm : m = (Fintype.card ι : ℝ)) (ht : t = ∑ i, (b i)^2) :
    t*(Real.log 2*(m-t) - (1-Real.log 2)) ≤ entropy a b := by
  obtain ⟨h,w⟩ := entropy_core a b hu ho hs hm ht
  have hmin := mul_le_mul_of_nonneg_left (min_le_left t (1/8))
    (show 0 ≤ 1-Real.log 2 by linarith [Real.log_two_lt_d9])
  linarith only [h,w,hmin]

theorem entropy_estimates (a b : ι → ℝ) (hu : ∀ i, (a i)^2+(b i)^2=1)
    (ho : (∑ i, a i*b i)=0) (hs : (∑ i, a i)^2 + (∑ i, b i)^2 ≤ 1)
    {m t z : ℝ} (hm : m = (Fintype.card ι : ℝ)) (hm7 : 7 ≤ m)
    (ht : t = ∑ i, (b i)^2) (htm : t ≤ m/2) (hzt : ∀ i, z ≤ (a i)^2) :
    693/1000*t*(m-t) - 307/8000 ≤ entropy a b ∧
    (t < 6/5 → 693/1000*t*(m-t) - 307/1000*min t (1/8) +
      113/1000*t*(m-4*t)*z ≤ entropy a b) := by
  obtain ⟨h,w⟩ := entropy_core a b hu ho hs hm ht
  have h0 : 0 ≤ t := by rw [ht]; exact sum_nonneg fun i _ => sq_nonneg _
  have hl : 0 ≤ Real.log 2 - 693/1000 := by linarith [Real.log_two_gt_d9]
  have h1 := mul_nonneg hl (mul_nonneg h0 (show 0 ≤ m-t by linarith))
  have h2 := mul_nonneg hl (le_min h0 (show (0:ℝ) ≤ 1/8 by norm_num))
  constructor
  · linarith only [h,w,h1,h2,min_le_right t (1/8)]
  · intro hsmall
    have hw := fourth_moment a b hu ho hm ht hzt (by linarith)
    linarith only [h,h1,h2,hw]

end Distinctions
