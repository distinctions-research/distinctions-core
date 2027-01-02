module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
/-!
# ReturnHome XVII to Gravity XVIII — staggered crossover

Use staggered singleton masks at a fixed site in a finite additive address group.
A release sees a return precisely on recurrence of its singleton. The intervening
empty masks do not match it. We count over all phases of a lap, mix the result
with clean same-velocity service, and prove both mean and worst-release rigidity.
The mask model is the input. There is no quantum channel assumption in these proofs.
-/

namespace Distinctions.Crossover

open Finset

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (D : G → G)

/-- Conjugating the contact by translation through k. -/
def pending (x k : G) : G := D (x - k) + k

def frequency (d : G) : ℝ :=
  ((univ.filter fun y => D y - y = d).card : ℝ) / Fintype.card G

/-- Count recurrences of the pending singleton among all 2m contacts. -/
def cross (x a : G) : ℝ :=
  ((univ.filter fun k => pending D x k = pending D x a).card : ℝ) / (2 * Fintype.card G)

def mean (x : G) : ℝ := (∑ a, cross D x a) / Fintype.card G

/-- Uniform releases, independent crossover probability θ and same-velocity rate 1/2. -/
def mixed (x : G) (θ : ℝ) : ℝ := (1 - θ) / 2 + θ * mean D x

omit [Fintype G] [DecidableEq G] in
theorem pending_offset (x k : G) : pending D x k - x = D (x - k) - (x - k) := by
  unfold pending
  abel

theorem cross_eq (x a : G) : cross D x a = frequency D (D (x - a) - (x - a)) / 2 := by
  unfold cross frequency
  have h : (univ.filter fun k => pending D x k = pending D x a).card =
      (univ.filter fun y => D y - y = D (x - a) - (x - a)).card := by
    refine card_bij (fun k _ => x - k) ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_univ, true_and] at *
      rw [← pending_offset, ← pending_offset, hk]
    · exact fun _ _ _ _ h => (Equiv.subLeft x).injective h
    · intro y hy
      refine ⟨x - y, ?_, sub_sub_cancel x y⟩
      simp only [mem_filter, mem_univ, true_and] at *
      apply (sub_left_inj (a := x)).mp
      rw [pending_offset, pending_offset, sub_sub_cancel, hy]
  rw [h]
  ring

/-- Uniform sampling is unchanged by relabelling the phases. In particular
the material frame D(x+k)−k uses k ↦ −k instead of k ↦ k. -/
def sampled (x : G) (σ : Equiv.Perm G) (a : G) : ℝ :=
  ((univ.filter fun k => pending D x (σ k) = pending D x (σ a)).card : ℝ) /
    (2 * Fintype.card G)

theorem sampled_eq (x : G) (σ : Equiv.Perm G) (a : G) :
    sampled D x σ a = cross D x (σ a) := by
  have h : (univ.filter fun k => pending D x (σ k) = pending D x (σ a)).card =
      (univ.filter fun i => pending D x i = pending D x (σ a)).card := by
    refine card_bij (fun k _ => σ k) (fun _ hk => ?_) (fun _ _ _ _ h => σ.injective h) ?_
    · simpa only [mem_filter, mem_univ, true_and] using hk
    · intro i hi
      exact ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩
  rw [sampled, cross, h]

theorem sampled_mean (x : G) (σ : Equiv.Perm G) :
    (∑ a, sampled D x σ a) / Fintype.card G = mean D x := by
  simp only [sampled_eq, Equiv.sum_comp σ (cross D x), mean]

omit [Fintype G] [DecidableEq G] in
theorem material_frame (x k : G) : pending D x (-k) = D (x + k) - k := by
  simp [pending, sub_eq_add_neg]

theorem regroup (f : G → ℝ) :
    (∑ y, f (D y - y)) / Fintype.card G = ∑ d, frequency D d * f d := by
  rw [← sum_fiberwise_of_maps_to' (s := univ) (t := univ) (g := fun y => D y - y)
    (fun _ _ => mem_univ _) f, Finset.sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_const, nsmul_eq_mul, frequency]
  ring

theorem frequency_sum : ∑ d, frequency D d = 1 := by
  have hm : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simpa [hm] using (regroup D (fun _ => 1)).symm

theorem frequency_nonneg (d : G) : 0 ≤ frequency D d :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem frequency_le_one (d : G) : frequency D d ≤ 1 := by
  rw [← frequency_sum D]
  exact single_le_sum (fun i _ => frequency_nonneg D i) (mem_univ d)

theorem frequency_one (d : G) : frequency D d = 1 ↔ ∀ y, D y = d + y := by
  have hm : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [frequency, div_eq_iff hm, one_mul, Nat.cast_inj, ← card_univ, card_filter_eq_iff]
  simp [sub_eq_iff_eq_add]

theorem mean_eq (x : G) : mean D x = (∑ d, frequency D d ^ 2) / 2 := by
  unfold mean
  simp only [cross_eq]
  have he : (∑ a, frequency D (D (x - a) - (x - a)) / 2) =
      ∑ y, frequency D (D y - y) / 2 :=
    (Equiv.subLeft x).sum_comp (fun y => frequency D (D y - y) / 2)
  rw [he]
  rw [regroup D (fun d => frequency D d / 2), Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem mixed_eq (x : G) (θ : ℝ) :
    mixed D x θ = (1 - θ * (1 - ∑ d, frequency D d ^ 2)) / 2 := by
  rw [mixed, mean_eq]
  ring

/-- The dominant offset controls the entire collision probability. -/
theorem dominant : ∃ d, (∑ e, frequency D e ^ 2) ≤ frequency D d := by
  obtain ⟨d, _, hd⟩ := univ.exists_max_image (frequency D) univ_nonempty
  refine ⟨d, ?_⟩
  calc
    _ ≤ ∑ e, frequency D e * frequency D d := sum_le_sum fun e he =>
      by rw [pow_two]; exact mul_le_mul_of_nonneg_left (hd e he) (frequency_nonneg D e)
    _ = _ := by rw [← Finset.sum_mul, frequency_sum, one_mul]

theorem mixed_le (x : G) {θ : ℝ} (hθ : 0 ≤ θ) : mixed D x θ ≤ 1/2 := by
  obtain ⟨d, hd⟩ := dominant D
  have h := mul_nonneg hθ (sub_nonneg.mpr (hd.trans (frequency_le_one D d)))
  rw [mixed_eq]
  linarith only [h]

/-- Fraction of the wiring that must be changed to realize shift d. -/
def exceptions (d : G) : ℝ :=
  ((univ.filter fun y => D y ≠ d + y).card : ℝ) / Fintype.card G

theorem exceptions_eq (d : G) : exceptions D d = 1 - frequency D d := by
  have hm : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [eq_sub_iff_add_eq, exceptions, frequency]
  simp only [sub_eq_iff_eq_add]
  rw [add_comm, ← add_div, ← Nat.cast_add, card_filter_add_card_filter_not,
    card_univ, div_self hm]

/-- At positive crossover, losing at most ε permits at most a 2ε/θ fraction
of exceptional addresses relative to a single translation. -/
theorem near_shift (x : G) {θ ε : ℝ} (hθ : 0 < θ) (hs : 1/2 - ε ≤ mixed D x θ) :
    ∃ d, exceptions D d ≤ 2 * ε / θ := by
  obtain ⟨d, hd⟩ := dominant D
  refine ⟨d, ?_⟩
  rw [exceptions_eq, le_div_iff₀ hθ]
  rw [mixed_eq] at hs
  linarith only [hs, mul_le_mul_of_nonneg_left hd hθ.le]

theorem saturated_iff (x : G) {θ : ℝ} (hθ : 0 < θ) :
    mixed D x θ = 1/2 ↔ ∃ d, ∀ y, D y = d + y := by
  constructor
  · intro eq
    obtain ⟨d, hd⟩ := near_shift D x (ε := 0) hθ (by rw [eq, sub_zero])
    simp only [exceptions_eq, mul_zero, zero_div] at hd
    exact ⟨d, (frequency_one D d).mp (le_antisymm (frequency_le_one D d)
      (sub_nonpos.mp hd))⟩
  · rintro ⟨d, hd⟩
    have h : (∑ e, frequency D e ^ 2) = 1 := by
      obtain ⟨e, he⟩ := dominant D
      refine le_antisymm (he.trans (frequency_le_one D e)) ?_
      have h1 : frequency D d ^ 2 ≤ ∑ e, frequency D e ^ 2 :=
        single_le_sum (fun e _ => sq_nonneg (frequency D e)) (mem_univ d)
      rwa [(frequency_one D d).mpr hd, one_pow] at h1
    rw [mixed_eq, h]
    ring

theorem no_crossover (x : G) : mixed D x 0 = 1/2 := by
  simp [mixed]

/-- A single site suffices if every crossover there must beat one quarter. -/
theorem every_release (x : G) (good : ∀ a, 1/4 < cross D x a) :
    ∃ d, ∀ y, D y = d + y := by
  have heavy (y : G) : 1/2 < frequency D (D y - y) := by
    have h := good (x - y)
    rw [cross_eq, sub_sub_cancel] at h
    linarith only [h]
  refine ⟨D 0 - 0, fun y => sub_eq_iff_eq_add.mp ?_⟩
  by_contra ne
  have h : ∑ d ∈ ({D y - y, D 0 - 0} : Finset G), frequency D d ≤
      ∑ d, frequency D d := sum_le_univ_sum_of_nonneg (frequency_nonneg D)
  rw [sum_pair ne, frequency_sum] at h
  linarith only [h, heavy y, heavy 0]

/-- Four-cycle parity-exchanging permutation (01)(23). -/
def reflection : Equiv.Perm (Fin 4) := Equiv.subLeft 1

theorem reflection_quarter (x a : Fin 4) : cross reflection x a = 1/4 := by
  have h : ∀ y : Fin 4, (univ.filter fun z =>
      reflection z - z = reflection y - y).card = 2 := by decide
  rw [cross_eq, frequency, h, Fintype.card_fin]
  norm_num

theorem reflection_mixed (x : Fin 4) (θ : ℝ) :
    mixed reflection x θ = 1/2 - θ/4 := by
  simp only [mixed, mean, reflection_quarter, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num
  ring

/-- For this nontranslation the quarter threshold cannot be relaxed, and
the constant 2 in the exceptional-fraction bound is attained for every θ > 0. -/
theorem sharp (x : Fin 4) {θ : ℝ} (hθ : 0 < θ) :
    (¬ ∃ d, ∀ y, reflection y = d + y) ∧
    (∀ a, cross reflection x a = 1/4) ∧
    IsLeast (Set.range (exceptions reflection)) (2 * (1/2 - mixed reflection x θ) / θ) := by
  have floor (d : Fin 4) : 1/2 ≤ exceptions reflection d := by
    have h : ∀ e : Fin 4,
        2 ≤ (univ.filter fun y => reflection y ≠ e + y).card := by decide
    rw [exceptions, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ ((univ.filter fun y => reflection y ≠ d + y).card : ℝ) :=
      by exact_mod_cast h d
    norm_num
    linarith only [h2]
  have he : 2 * (1/2 - mixed reflection x θ) / θ = 1/2 := by
    rw [reflection_mixed, div_eq_iff hθ.ne']
    ring
  rw [he]
  refine ⟨?_, reflection_quarter x, ⟨⟨1, ?_⟩, ?_⟩⟩
  · rintro ⟨d, hd⟩
    have h := floor d
    rw [exceptions_eq, (frequency_one reflection d).mpr hd] at h
    norm_num at h
  · have h : (univ.filter fun y => reflection y ≠ 1 + y).card = 2 := by decide
    rw [exceptions, h, Fintype.card_fin]
    norm_num
  · rintro _ ⟨d, rfl⟩
    exact floor d

end
end Distinctions.Crossover
