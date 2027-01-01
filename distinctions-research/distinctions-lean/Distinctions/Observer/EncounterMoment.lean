module

public import Distinctions.Observer.EncounterOrder

@[expose] public section

/-!
# Keep the sign of the rounding error

For a terminal lift l let b mark rounding to five instead of one
and put q = 1 + 4b - l. The contribution on the high branches is
d. When their weight h is small, use the coefficient 16b-1 in
Cauchy-Schwarz. This charges the two kinds of rounding together.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Finset

variable {ι : Type*} [Fintype ι]

theorem weighted (w c q : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * c i * q i)^2 ≤ (∑ i, w i * (c i)^2) * ∑ i, w i * (q i)^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  · exact fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  · intros
    ring

structure Rounding (w b q : ι → ℝ) (h d e : ℝ) : Prop where
  positive : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  indicator : ∀ i, b i ^ 2 = b i
  mass : ∑ i, w i * b i = h
  high : ∑ i, w i * b i * q i = d
  mean : ∑ i, w i * q i = 4*h - 1/4
  chord : ∑ i, w i * (q i)^2 ≤ e

variable {w b q : ι → ℝ} {h d e : ℝ}

theorem moments (r : Rounding w b q h d e) :
    d^2 ≤ h*e ∧ (16*d-4*h+1/4)^2 ≤ (224*h+1)*e := by
  have k (c : ι → ℝ) := (weighted w c q r.positive).trans
    (mul_le_mul_of_nonneg_left r.chord
      (sum_nonneg fun i _ => mul_nonneg (r.positive i) (sq_nonneg (c i))))
  have k₁ := k b
  simp only [r.indicator,r.high,r.mass] at k₁
  refine ⟨k₁,?_⟩
  have k₂ := k (fun i => 16*b i-1)
  have a (i : ι) : w i * (16*b i-1) * q i =
      16 * (w i * b i * q i) - w i * q i := by ring
  have u (i : ι) : w i * (16*b i-1)^2 = 224*(w i * b i) + w i := by
    calc
      _ = w i * (256*b i^2 - 32*b i + 1) := by ring
      _ = _ := by rw [r.indicator]; ring
  simp only [a,u,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    r.high,r.mass,r.mean,r.total] at k₂
  linarith only [k₂]

theorem rounded_loss (r : Rounding w b q h d e) {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ t) (he : e ≤ t^2) (loss : h-a ≤ 4*d) :
    1/16-t ≤ a := by
  by_cases far : 1/16 ≤ t
  · linarith
  obtain ⟨hi,all⟩ := moments r
  by_cases small : h ≤ 1/16
  · have pos : 0 ≤ e := le_trans
      (sum_nonneg fun i _ => mul_nonneg (r.positive i) (sq_nonneg (q i))) r.chord
    have bound : (16*d-4*h+1/4)^2 ≤ (4*t)^2 := by
      nlinarith only [all,mul_le_mul_of_nonneg_right small pos,he,pos]
    nlinarith
  · have pos : 0 ≤ h := by linarith
    have hsq : (4*d)^2 ≤ (h-1/16+t)^2 := by
      have m : 0 ≤ (h-1/16)*(2-16*t) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [hi,mul_le_mul_of_nonneg_left he pos,mul_nonneg ht m,
        sq_nonneg (h-1/16)]
    nlinarith

end Distinctions.Observer.Encounter
