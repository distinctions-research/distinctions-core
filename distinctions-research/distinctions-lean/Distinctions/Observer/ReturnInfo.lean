module

public import Distinctions.Observer.ReturnCode

@[expose] public section

/-!
# Endpoint information from a prediction code

A launch reference gives every unseen bit a fair price. A different
distribution of histories can improve the predictions. Its relative
entropy against the launch reference pays for the improvement.

The argument is classical. It does not assign a simultaneous path law
to incompatible quantum measurements.
-/

noncomputable section
namespace Distinctions.Observer.ReturnArrow
open Finset Real ReturnPath

variable {I Ω : Type*} [Fintype I] [Fintype Ω]

def cost (p q : Ω → ℝ) := (∑ x, p x * log (p x / q x)) / log 2

/-- The four observed frequencies, in expectation over a uniformly
sampled cut. No independence of the reports is assumed. -/
def Frequencies (p : Ω → ℝ) (D M : I → Ω → Bool) (u e : ℝ) : Prop :=
  ∀ g : Bool → Bool → ℝ, ∑ x, p x * ∑ i, g (D i x) (M i x) =
    Fintype.card I * table u e g

variable {p q : Ω → ℝ} {D M : I → Ω → Bool} {u e : ℝ}

theorem seen (hp : ∀ x, 0 ≤ p x) (freq : Frequencies p D M u e)
    (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (he : e ∈ Set.Icc (0:ℝ) (1/2))
    (x : Ω) (hx : 0 < p x) (i : I) : 0 < cell u e (D i x) (M i x) := by
  let g := fun d m => if cell u e d m = 0 then (1:ℝ) else 0
  have nn (d m) : 0 ≤ g d m := by unfold g; split <;> norm_num
  have h : table u e g = 0 := by
    apply sum_eq_zero
    intro d _
    apply sum_eq_zero
    intro m _
    unfold g
    split <;> simp_all only [mul_zero, zero_mul]
  have zero := freq g
  rw [h,mul_zero] at zero
  have atx := (sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_nonneg (hp y) (sum_nonneg (fun j _ => nn (D j y) (M j y))))).mp
      zero x (mem_univ x)
  have each := (sum_eq_zero_iff_of_nonneg (fun j _ => nn (D j x) (M j x))).mp
    ((mul_eq_zero.mp atx).resolve_left hx.ne') i (mem_univ i)
  apply lt_of_le_of_ne (cell_nonneg hu he _ _)
  intro bad
  simp [g,bad.symm] at each

/-- Change of measure, with the zero-mass case kept explicit. -/
theorem compare_code {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (bet : I → ℝ)
    (hn : ∀ i, 0 ≤ bet i) (pos : 0 < a → ∀ i, 0 < bet i) :
    a * (∑ i, log (bet i)) ≤ a * log (a/b) + (b * ∏ i, bet i) - a := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    simpa using mul_nonneg hb.le (prod_nonneg (s := univ) (fun i _ => hn i))
  have hp := prod_pos (s := univ) fun i _ => pos h i
  have key := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos hp (div_pos h hb))) h.le
  rw [log_div hp.ne' (div_pos h hb).ne', log_prod _ _ (fun i _ => (pos h i).ne'),
    mul_sub, mul_sub, show a * ((∏ i, bet i)/(a/b)) = b * ∏ i, bet i by field_simp; exact mul_comm _ _] at key
  linarith

/-- Classical one-pass endpoint bound. Every test contributes, even when
all the tests reuse one working register. -/
theorem endpoint [LinearOrder I] (scan : Scan q D M)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (mp : ∑ x, p x = 1) (mq : ∑ x, q x = 1)
    (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (he : e ∈ Set.Icc (0:ℝ) (1/2))
    (freq : Frequencies p D M u e) :
    Fintype.card I * price u e ≤ cost p q := by
  let b := fun i x => code u e (D i x) (M i x)
  have nn (d m) : 0 ≤ code u e d m := by
    unfold code
    split
    · norm_num
    exact div_nonneg (mul_nonneg (by norm_num) (cell_nonneg hu he _ _))
      (add_nonneg (cell_nonneg hu he _ _) (cell_nonneg hu he _ _))
  have h := sum_le_sum (s := univ) fun x _ => compare_code (hp x) (hq x) (fun i => b i x)
    (fun i => nn _ _) (fun hx i => code_pos hu he (seen hp freq hu he x hx i))
  have norm : ∑ x, q x * ∏ i, b i x = 1 := by
    unfold b
    rw [paired_sum (paired_code scan u e), mq, one_pow, one_mul]
  rw [sum_sub_distrib, sum_add_distrib, norm, mp, add_sub_cancel_right] at h
  have hfreq := freq (fun d m => log (code u e d m))
  rw [price_identity hu he, ← mul_assoc] at hfreq
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr (hfreq.symm.trans_le h)

end Distinctions.Observer.ReturnArrow
