module

public import Distinctions.Formation.Uniformization
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# First passage for the four-slot chain

Finite paths carry products of the uniformized transition probabilities.
We prove that survival through n epochs has a summable geometric bound,
and that the first hitting epoch is a probability law. Both the tail
series and the probability-weighted sum of conditional clock times
give the certified mean. The clock convention is one independent waiting
time of mean 1/50 per epoch, including virtual self transitions.
-/

namespace Distinctions.Formation.Uniformization
open Filter Topology

noncomputable section

def alive (x : Config) : ℝ := if 2 ≤ active x then 1 else 0

def advance (f : Config → ℝ) (x : Config) : ℝ := ∑ y, step x y * f y

theorem advance_mono {f h : Config → ℝ} (hfh : ∀ x, f x ≤ h x) (x : Config) :
    advance f x ≤ advance h x :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hfh y) (step_nonneg x y)

theorem advance_nonneg {f : Config → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Config) :
    0 ≤ advance f x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (step_nonneg x y) (hf y)

theorem advance_mul (a : ℝ) (f : Config → ℝ) (x : Config) :
    advance (fun y => a * f y) x = a * advance f x := by
  simp only [advance, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem advance_sub (f h : Config → ℝ) (x : Config) :
    advance (fun y => f y - h y) x = advance f x - advance h x := by
  simp only [advance, mul_sub, Finset.sum_sub_distrib]

/-- Probability of no hit at any of the times 0, ..., n. -/
def survival : ℕ → Config → ℝ
  | 0 => alive
  | n + 1 => advance (survival n)

theorem survival_dead (n : ℕ) (x : Config) (hx : active x ≤ 1) :
    survival n x = 0 := by
  induction n with
  | zero => exact if_neg (by omega)
  | succ n ih => exact (absorbed _ hx _).trans ih

theorem survival_nonneg (n : ℕ) (x : Config) : 0 ≤ survival n x := by
  induction n generalizing x with
  | zero => unfold survival alive; split <;> norm_num
  | succ n ih => exact advance_nonneg ih x

theorem survival_decreases (n : ℕ) (x : Config) :
    survival (n + 1) x ≤ survival n x := by
  induction n generalizing x with
  | zero =>
    by_cases h : 2 ≤ active x
    · calc
        _ ≤ advance (fun _ => 1) x :=
          advance_mono (f := alive) (fun y => by unfold alive; split <;> norm_num) x
        _ = survival 0 x := by simp [survival, alive, h, advance, step_mass]
    · rw [survival_dead _ _ (by omega), survival_dead _ _ (by omega)]
  | succ n ih => exact advance_mono ih x

/-- A path lists the n successive states, with x supplied separately. -/
abbrev Path (n : ℕ) := Fin n → Config

def pathWeight : (n : ℕ) → Config → Path n → ℝ
  | 0, _, _ => 1
  | n + 1, x, p => step x (p 0) * pathWeight n (p 0) (Fin.tail p)

def pathSurvives : (n : ℕ) → Config → Path n → ℝ
  | 0, x, _ => alive x
  | n + 1, x, p => alive x * pathSurvives n (p 0) (Fin.tail p)

theorem pathWeight_nonneg (n : ℕ) (x : Config) (p : Path n) : 0 ≤ pathWeight n x p := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (step_nonneg _ _) (ih _ _)

private theorem path_sum_succ (n : ℕ) (f : Path (n + 1) → ℝ) :
    ∑ p, f p = ∑ y : Config, ∑ q : Path n, f (Fin.cons y q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Config)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem pathWeight_sum (n : ℕ) (x : Config) : ∑ p, pathWeight n x p = 1 := by
  induction n generalizing x with
  | zero => simp [pathWeight]
  | succ n ih =>
    rw [path_sum_succ]
    simp only [pathWeight, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih, mul_one, step_mass]

theorem survival_paths (n : ℕ) (x : Config) :
    ∑ p, pathWeight n x p * pathSurvives n x p = survival n x := by
  induction n generalizing x with
  | zero => simp [pathWeight, pathSurvives, survival]
  | succ n ih =>
    rw [path_sum_succ]
    by_cases h : 2 ≤ active x
    · simp only [pathWeight, pathSurvives, Fin.cons_zero, Fin.tail_cons,
        show alive x = 1 from if_pos h, one_mul, mul_assoc, ← Finset.mul_sum, ih]
      rfl
    · simp only [pathSurvives, show alive x = 0 from if_neg h, zero_mul, mul_zero,
        Finset.sum_const_zero, survival_dead _ x (by omega)]

/-- First hitting law, including the atom at zero for initially dead states. -/
def firstHit : ℕ → Config → ℝ
  | 0, x => 1 - survival 0 x
  | n + 1, x => survival n x - survival (n+1) x

theorem firstHit_nonneg (n : ℕ) (x : Config) : 0 ≤ firstHit n x := by
  cases n with
  | zero => simp only [firstHit, survival, alive]; split <;> norm_num
  | succ n => exact sub_nonneg.mpr (survival_decreases _ _)

theorem firstHit_sum (n : ℕ) (x : Config) :
    ∑ j ∈ Finset.range (n+1), firstHit j x = 1 - survival n x := by
  rw [Finset.sum_range_succ']
  simp only [firstHit, Finset.sum_range_sub' (fun j => survival j x)]
  ring

/-- Candidate mean in epochs, obtained from the exact rational vector. -/
def ticks (x : Config) : ℝ := 50 * (mean x : ℝ)

theorem ticks_bounds (x : Config) : 0 ≤ ticks x ∧ ticks x ≤ 100 := by
  simp only [ticks, mean, Rat.cast_div, Rat.cast_intCast, denominator]
  unfold numerator
  split <;> norm_num

theorem ticks_step (x : Config) : advance ticks x = ticks x - alive x := by
  unfold ticks
  rw [advance_mul, advance, step_apply]
  by_cases h : 2 ≤ active x
  · rw [if_pos h, (mean_solves x).1 h, alive, if_pos h]
    ring
  · simp [alive, h]

theorem alive_le_ticks (x : Config) : alive x ≤ ticks x := by
  have h := advance_nonneg (f := ticks) (fun y => (ticks_bounds y).1) x
  rwa [ticks_step, sub_nonneg] at h

theorem ticks_contraction (x : Config) : advance ticks x ≤ (99/100) * ticks x := by
  rw [ticks_step]
  by_cases h : 2 ≤ active x
  · rw [alive, if_pos h]
    linarith only [(ticks_bounds x).2]
  · have hz := (mean_solves x).2 (by omega)
    simp [ticks, hz, alive, h]

/-- The truncation error after n terms is the expected remaining time
at epoch n. Its geometric envelope gives a quantitative error estimate. -/
def residual : ℕ → Config → ℝ
  | 0 => ticks
  | n+1 => advance (residual n)

theorem residual_diff (n : ℕ) (x : Config) :
    residual n x - residual (n+1) x = survival n x := by
  induction n generalizing x with
  | zero => simp only [residual, survival, ticks_step, sub_sub_cancel]
  | succ n ih =>
    change advance (residual n) x - advance (residual (n+1)) x = advance (survival n) x
    rw [← advance_sub]
    simp only [ih]

theorem residual_bounds (n : ℕ) (x : Config) :
    survival n x ≤ residual n x ∧ residual n x ≤ (99/100)^n * ticks x := by
  induction n generalizing x with
  | zero => simpa [survival, residual] using alive_le_ticks x
  | succ n ih =>
    refine ⟨advance_mono (fun y => (ih y).1) x, ?_⟩
    calc
      residual (n+1) x ≤ advance (fun y => (99/100)^n * ticks y) x :=
        advance_mono (fun y => (ih y).2) x
      _ = (99/100)^n * advance ticks x := advance_mul _ _ _
      _ ≤ (99/100)^n * ((99/100) * ticks x) :=
        mul_le_mul_of_nonneg_left (ticks_contraction x) (by positivity)
      _ = _ := by rw [pow_succ, mul_assoc]

theorem survival_bound (n : ℕ) (x : Config) : survival n x ≤ (99/100)^n * ticks x :=
  (residual_bounds n x).1.trans (residual_bounds n x).2

theorem residual_tendsto (x : Config) : Tendsto (fun n => residual n x) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (survival_nonneg n x).trans (residual_bounds n x).1)
    (fun n => (residual_bounds n x).2) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 99/100) (by norm_num)).mul_const (ticks x)

theorem survival_hasSum (x : Config) : HasSum (fun n => survival n x) (ticks x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => survival_nonneg n x)]
  have he (n : ℕ) : ∑ i ∈ Finset.range n, survival i x = ticks x - residual n x := by
    simp only [← residual_diff, Finset.sum_range_sub' (fun i => residual i x)]
    rfl
  simp only [he]
  simpa using (tendsto_const_nhds (x := ticks x)).sub (residual_tendsto x)

theorem survival_tendsto (x : Config) : Tendsto (fun n => survival n x) atTop (𝓝 0) :=
  (survival_hasSum x).summable.tendsto_atTop_zero

/-- Absorption occurs with probability one. -/
theorem firstHit_hasSum (x : Config) : HasSum (fun n => firstHit n x) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => firstHit_nonneg n x),
    ← tendsto_add_atTop_iff_nat 1]
  simp only [firstHit_sum]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (survival_tendsto x)


private theorem weighted_tail_tendsto (x : Config) :
    Tendsto (fun n : ℕ => (n : ℝ) * survival n x) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (survival_nonneg n x))
    (fun n => mul_le_mul_of_nonneg_left (survival_bound n x) (Nat.cast_nonneg _)) ?_
  simpa only [pow_one, mul_assoc, zero_mul] using
    (tendsto_pow_const_mul_const_pow_of_lt_one 1
      (by norm_num : (0 : ℝ) ≤ 99/100) (by norm_num)).mul_const (ticks x)

/-- Summation by parts for the hitting epoch truncated at n. -/
theorem firstMoment_partial (x : Config) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (i : ℝ) * firstHit i x =
      (∑ i ∈ Finset.range n, survival i x) - (n : ℝ) * survival n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, firstHit]
    push_cast
    ring

/-- The first hitting epoch has finite expectation. -/
theorem firstMoment_hasSum (x : Config) :
    HasSum (fun n : ℕ => (n : ℝ) * firstHit n x) (ticks x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (Nat.cast_nonneg _) (firstHit_nonneg n x)), ← tendsto_add_atTop_iff_nat 1]
  simp only [firstMoment_partial]
  have h := (hasSum_iff_tendsto_nat_of_nonneg (fun n => survival_nonneg n x) _).mp
    (survival_hasSum x)
  simpa using h.sub (weighted_tail_tendsto x)

/-- Expected duration as the sum of mean waiting times times survival. -/
theorem duration_tail_hasSum (x : Config) :
    HasSum (fun n => survival n x / 50) (mean x : ℝ) := by
  simpa [ticks] using (survival_hasSum x).div_const 50

/-- Conditioning on the hitting epoch n gives the same mean duration.
The mean time of n ticks of the rate-50 clock is n/50. -/
theorem duration_hasSum (x : Config) :
    HasSum (fun n : ℕ => (n : ℝ) / 50 * firstHit n x) (mean x : ℝ) := by
  simpa [ticks, div_mul_eq_mul_div] using (firstMoment_hasSum x).div_const 50

theorem aligned_duration :
    ∑' n : ℕ, (n : ℝ) / 50 * firstHit n (1, 1, 1, 1) = 191639237 / 123475200 := by
  rw [(duration_hasSum _).tsum_eq, aligned_mean]
  norm_num

end
end Distinctions.Formation.Uniformization
