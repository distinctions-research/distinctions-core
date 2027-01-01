module

public import Distinctions.Emergence.SmallTime
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Information in the parity after return

`Return_and_record.md` §5, Theorem 3, first coefficient in bits.
The missing-flip terms have a nonzero derivative for an individual
placement but their derivatives cancel on averaging.
-/

namespace Distinctions.Emergence.Window
open Filter Topology FiniteProbInfo
noncomputable section

/-- Relative entropy of two Bernoulli laws, in nats. -/
def binaryKL (p q : ℝ) := p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q))

private theorem derivative_zero {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 a)) :
    HasDerivWithinAt (fun t => t * (f t / t)) a (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp [slope_def_field, ht'.ne']

private theorem binary_limit {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 a))
    (hg : Tendsto (fun t => g t / t) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t => binaryKL (f t) (g t) / t) (𝓝[>] 0)
      (𝓝 (a * Real.log (a/b) + (b-a))) := by
  have hd := ((derivative_zero hf).const_sub 1).div
    ((derivative_zero hg).const_sub 1) (by simp)
  have hl := (hd.log (by simp))
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hl
  have h₀ : Tendsto (fun t => Real.log ((1-f t)/(1-g t)) / t)
      (𝓝[>] 0) (𝓝 (b-a)) := by
    simp only [zero_mul, sub_zero, one_mul, mul_one, one_pow, div_one, neg_sub_neg] at hl
    apply hl.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp [slope_def_field, mul_div_cancel₀ _ ht'.ne']
  have h₁ : Tendsto (fun t => 1-f t) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (ht.mul hf)
    simp only [zero_mul, sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [mul_div_cancel₀ _ ht'.ne']
  have h := (hf.mul ((hf.div hg hb.ne').log (div_pos ha hb).ne')).add (h₁.mul h₀)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Pi.div_apply, div_div_div_cancel_right₀ ht'.ne', binaryKL, add_div,
    div_mul_eq_mul_div, mul_div_assoc]

variable {H : Type*} [Fintype H] (M : Model H) (P : Law H)

theorem pi_pos (i : Fin 3) : 0 < pi i := by
  fin_cases i <;> norm_num [pi]

theorem pi_sum : ∑ i, pi i = 1 := by norm_num [pi, Fin.sum_univ_succ]

theorem predicted_pos (i : Fin 3) : 0 < predicted M P i := by
  have hr := div_pos (R_pos M P true) (R_pos M P false)
  have ha := M.a_pos
  have hb := M.b_pos
  have hu := M.u_pos
  have hv := M.v_pos
  unfold predicted slopes
  rw [Pi.smul_apply, smul_eq_mul]
  apply mul_pos hr
  fin_cases i <;> norm_num [halfWindow, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    positivity

def bar := ∑ i, pi i * predicted M P i

theorem bar_pos : 0 < bar M P :=
  Finset.sum_pos (fun i _ => mul_pos (pi_pos i) (predicted_pos M P i)) Finset.univ_nonempty

def marginal (t : ℝ) := ∑ i, placement M P i t * parity M P i t

theorem placement_limit (i : Fin 3) :
    Tendsto (placement M P i) (𝓝[>] 0) (𝓝 (pi i)) := by
  have h := (placement_expansion M P i).trans_tendsto nhdsWithin_le_nhds
  simpa using h.add_const (pi i)

theorem marginal_limit :
    Tendsto (fun t => marginal M P t / t) (𝓝[>] 0) (𝓝 (bar M P)) := by
  simp only [marginal, Finset.sum_div, mul_div_assoc, bar]
  exact tendsto_finset_sum _ fun i _ => (placement_limit M P i).mul (parity_limit M P i)

/-- Mutual information of the placement and parity, in bits. -/
def information (t : ℝ) :=
  (∑ i, placement M P i t * binaryKL (parity M P i t) (marginal M P t)) / Real.log 2

def coefficient :=
  (∑ i, pi i * (predicted M P i * Real.log (predicted M P i / bar M P))) / Real.log 2

theorem information_limit :
    Tendsto (fun t => information M P t / t) (𝓝[>] 0) (𝓝 (coefficient M P)) := by
  let q := fun i => predicted M P i * Real.log (predicted M P i / bar M P)
  have h : Tendsto (fun t => ∑ i, placement M P i t *
      (binaryKL (parity M P i t) (marginal M P t) / t)) (𝓝[>] 0)
      (𝓝 (∑ i, pi i * (q i + (bar M P - predicted M P i)))) :=
    tendsto_finset_sum _ fun i _ => (placement_limit M P i).mul
      (binary_limit (predicted_pos M P i) (bar_pos M P) (parity_limit M P i)
        (marginal_limit M P))
  have he : ∑ i, pi i * (bar M P - predicted M P i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pi_sum, one_mul]
    exact sub_self _
  simp only [mul_add, Finset.sum_add_distrib, he, add_zero] at h
  apply (h.div_const (Real.log 2)).congr'
  exact Eventually.of_forall fun t => by
    simp only [information, ← mul_div_assoc, ← Finset.sum_div]
    ring

private theorem entropy_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos ha hb)) ha.le
  simpa [mul_sub, mul_div_cancel₀ _ ha.ne'] using h

private theorem entropy_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  have h := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hb ha)
      (fun he => hne ((div_eq_one_iff_eq ha.ne').mp he).symm)) ha
  rw [← inv_div a b, Real.log_inv, mul_neg, mul_sub, mul_one, inv_div, mul_div_cancel₀ _ ha.ne'] at h
  linarith only [h]

/-- The information coefficient is strictly positive for every genuine
receiver response, even with reciprocal influence and selection. -/
theorem coefficient_pos (hne : M.v ≠ M.u) : 0 < coefficient M P := by
  have hex : ∃ i, predicted M P i ≠ bar M P := by
    by_contra! h
    exact hne ((constant_iff (div_pos (R_pos M P true) (R_pos M P false)) M.u_pos
      (div_pos M.b_pos M.a_pos)).mp ⟨bar M P, funext h⟩).2
  obtain ⟨i, hi⟩ := hex
  have hz : ∑ j, pi j * (predicted M P j - bar M P) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pi_sum, one_mul]
    exact sub_self _
  apply div_pos _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [← hz]
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
    (entropy_lower (predicted_pos M P j) (bar_pos M P)) (pi_pos j).le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
      (entropy_strict (predicted_pos M P i) (bar_pos M P) hi) (pi_pos i)⟩

theorem information_pos (hne : M.v ≠ M.u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < information M P t := by
  filter_upwards [eventually_mem_nhdsWithin,
    (information_limit M P).eventually_const_lt (coefficient_pos M P hne)] with t ht h
  have ht' : 0 < t := ht
  simpa using (lt_div_iff₀ ht').mp h

end
end Distinctions.Emergence.Window
