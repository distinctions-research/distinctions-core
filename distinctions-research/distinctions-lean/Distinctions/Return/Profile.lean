module

public import Distinctions.Return.Survival
public import Distinctions.Forgetting.Replacement

@[expose] public section

/-!
# Finite size bias and cancellation in the return score

This is the exact finite part of §3 of Survival and Return. The last
identity applies if a signal is inversely proportional to length.
Deducing such scaling from a continuum expansion is a separate step.
-/
noncomputable section
namespace Distinctions.Return
open Finset FiniteProbInfo Matrix
variable {Ω : Type*} [Fintype Ω] (P : Law Ω) (m : Ω → ℕ)

def meanLength := P.mean (fun i => (m i : ℝ))

theorem meanLength_pos (hm : ∀ i, 0 < P.mass i → 0 < m i) : 0 < meanLength P m := by
  have h : ∃ i, 0 < P.mass i := by
    by_contra! hn
    have he := sum_nonpos (s:=univ) (fun i _ => hn i)
    rw [P.total] at he
    exact not_le_of_gt zero_lt_one he
  obtain ⟨i,hi⟩ := h
  exact sum_pos' (fun k _ => mul_nonneg (P.nonneg _) (Nat.cast_nonneg _))
    ⟨i,mem_univ i,mul_pos hi (Nat.cast_pos.mpr (hm i hi))⟩

/-- Draw a circuit in proportion to its number of actual challenge locations. -/
def lengthBias (h : 0 < meanLength P m) : Law Ω where
  mass i := P.mass i * m i / meanLength P m
  nonneg _ := div_nonneg (mul_nonneg (P.nonneg _) (Nat.cast_nonneg _)) h.le
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ h.ne'

theorem weighted (h : 0 < meanLength P m) (f : Ω → ℝ) :
    P.mean (fun i => m i * f i) = meanLength P m * (lengthBias P m h).mean f := by
  rw [Law.mean,Law.mean,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [lengthBias]
  field_simp
  ring

theorem finite_score (h : 0 < meanLength P m) (c n : ℝ) (f : Ω → ℝ) :
    P.mean (fun i => m i * c * (n - f i)) =
      c * meanLength P m * (n - (lengthBias P m h).mean f) := by
  have he : (fun i => (m i : ℝ) * c * (n - f i)) = fun i => (m i : ℝ) * (c * (n - f i)) := by
    funext i; ring
  rw [he,weighted,Law.mean_scale,Law.mean_sub,Law.mean_const]
  ring

/-- Inverse-length scaling cancels the extensive charge for every law
supported at positive lengths, including arbitrarily sparse schedules. -/
theorem cancellation (hm : ∀ i, 0 < P.mass i → 0 < m i) (c : ℝ) :
    meanLength P m * (lengthBias P m (meanLength_pos P m hm)).mean
      (fun i => c / m i) = c := by
  rw [← weighted]
  refine (P.mean_on_support (Y:=fun _ => c) ?_).trans (P.mean_const c)
  intro i hi
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (hm i hi) : (0:ℝ) < m i).ne'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem average_deriv (T : Ω → ℝ → Matrix ι ι ℝ) (c n : ℝ) (f : Ω → ℝ)
    (hm : ∀ i, 0 < m i) (hp : ∀ i, 0 < trace (T i 0 ^ m i))
    (hd : ∀ i a b, HasDerivAt (fun t => T i t a b) (-(n-f i) * (c * T i 0 a b)) 0) :
    HasDerivAt (fun t => P.mean (fun i => -Real.log (survival (T i) (m i) t)))
      (c * meanLength P m *
        (n - (lengthBias P m (meanLength_pos P m (fun i _ => hm i))).mean f)) 0 := by
  rw [← finite_score]
  unfold Law.mean
  apply HasDerivAt.sum
  intro i _
  have hi := (survival_deriv (T:=T i) (B:=c • T i 0) (n-f i) (hd i) (m i) (hp i)).2
  rw [constant_coefficient _ _ (hm i) (hp i)] at hi
  exact hi.const_mul (P.mass i)


/-- Averaging the survivals before taking the logarithm produces the same
first variation as averaging the negative logarithms. Only at zero is
each unperturbed survival required to equal one. -/
theorem pooled_first {S : Ω → ℝ → ℝ} {d : Ω → ℝ}
    (hs : ∀ i, S i 0 = 1) (hd : ∀ i, DifferentiableAt ℝ (S i) 0)
    (hl : ∀ i, HasDerivAt (fun t => -Real.log (S i t)) (d i) 0) :
    HasDerivAt (fun t => -Real.log (P.mean (fun i => S i t))) (P.mean d) 0 := by
  have hev (i : Ω) : HasDerivAt (S i) (-(d i)) 0 := by
    have h := (hd i).hasDerivAt
    have he := ((h.log (by rw [hs]; exact one_ne_zero)).neg).unique (hl i)
    rw [hs,div_one] at he
    rw [← he,neg_neg]
    exact h
  have ha : HasDerivAt (fun t => P.mean (fun i => S i t)) (-(P.mean d)) 0 := by
    unfold Law.mean
    rw [← sum_neg_distrib]
    simp only [← mul_neg]
    exact HasDerivAt.sum fun i _ => (hev i).const_mul _
  have h₀ : P.mean (fun i => S i 0) = 1 := by simp only [hs,Law.mean_const]
  have h := (ha.log (by rw [h₀]; exact one_ne_zero)).neg
  simpa only [h₀,div_one,neg_neg] using h

theorem pooled_deriv (T : Ω → ℝ → Matrix ι ι ℝ) (c n : ℝ) (f : Ω → ℝ)
    (hm : ∀ i, 0 < m i) (hp : ∀ i, 0 < trace (T i 0 ^ m i))
    (hd : ∀ i a b, HasDerivAt (fun t => T i t a b) (-(n-f i) * (c * T i 0 a b)) 0) :
    HasDerivAt (fun t => -Real.log (P.mean (fun i => survival (T i) (m i) t)))
      (c * meanLength P m *
        (n - (lengthBias P m (meanLength_pos P m (fun i _ => hm i))).mean f)) 0 := by
  rw [← finite_score]
  refine pooled_first P (S:=fun i => survival (T i) (m i)) (fun i => div_self (hp i).ne') ?_ ?_
  · intro i
    have h := trace_power_deriv (T:=T i) (B:=(-(n-f i)) • (c • T i 0)) (hd i) (m i)
    exact (h.div_const _).differentiableAt
  intro i
  have hi := (survival_deriv (T:=T i) (B:=c • T i 0) (n-f i) (hd i) (m i) (hp i)).2
  rw [constant_coefficient _ _ (hm i) (hp i)] at hi
  exact hi

end Distinctions.Return
