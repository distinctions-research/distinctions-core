module

public import Spacetime.Crossover
public import Spacetime.OffsetVolume

@[expose] public section

/-!
# Staggered access, return cost and volume

All phases at a fixed site have equal weight. The fixed graph uses the same
map D as the singleton-mask crossover experiment. No bijectivity assumption
on D is needed. Only the comparison with the uniform-origin contact mean
requires a single forward cycle, with two contacts per index step.
-/

namespace Distinctions.AccessVolume

open Finset Crossover OffsetVolume

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (D : G → G)

theorem frequency_pos_iff (d : G) : 0 < frequency D d ↔ d ∈ offsets D := by
  have pos : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [frequency, lt_div_iff₀ pos, zero_mul, Nat.cast_pos, card_pos]
  simp [Finset.Nonempty, offsets, offset]

theorem cross_pos (x t : G) : 0 < cross D x t := by
  rw [cross_eq]
  exact div_pos ((frequency_pos_iff D _).mpr (mem_offsets D (x - t))) (by norm_num)

/-- Sum over exactly the realized offsets. -/
theorem support_sum (f : ℝ → ℝ) (zero : f 0 = 0) :
    ∑ d ∈ offsets D, f (frequency D d) = ∑ d, f (frequency D d) := by
  refine sum_subset (subset_univ _) fun d _ hd => ?_
  have h := not_lt.mp (mt (frequency_pos_iff D d).mp hd)
  rw [le_antisymm h (frequency_nonneg D d), zero]

theorem offsets_pos : 0 < ((offsets D).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_offsets D 0⟩)

/-- Average of the phase-by-phase reciprocal, at a specified site. -/
def meanReciprocal (x : G) : ℝ := (∑ t, 1 / cross D x t) / Fintype.card G

/-- Each occupied offset contributes exactly two to the average. -/
theorem reciprocal_law (x : G) :
    meanReciprocal D x = 2 * (offsets D).card := by
  have relabel : (∑ t, 1 / cross D x t) = ∑ y, 2 / frequency D (D y - y) := by
    simp only [cross_eq, one_div_div]
    exact (Equiv.subLeft x).sum_comp (fun y => 2 / frequency D (D y - y))
  rw [meanReciprocal, relabel, regroup D (fun d => 2 / frequency D d),
    ← support_sum D (fun p => p * (2 / p)) (by simp)]
  calc
    _ = ∑ _d ∈ offsets D, (2 : ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ ((frequency_pos_iff D d).mpr hd).ne']
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- A large ball at one center constrains every site, although the phase
witness may vary with the site. No cycle hypothesis enters the bound. -/
theorem weak_phase (a center : G) {k r : ℕ} (hk : 0 < k)
    (large : (2 * r + 1) ^ k < (ball a D center r).card) (x : G) :
    ∃ t, cross D x t ≤ 1 / (2 * (k : ℝ)) := by
  have lower : k ≤ (offsets D).card := by
    by_contra! few
    have small := Nat.pow_le_pow_right (n := 2 * r + 1) (by omega) few
    exact (not_lt_of_ge ((volume a D center r).trans small)) large
  obtain ⟨t, _, best⟩ := univ.exists_max_image (fun s => 1 / cross D x s) univ_nonempty
  have bound : meanReciprocal D x ≤ 1 / cross D x t := by
    rw [meanReciprocal, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    have h := sum_le_sum best
    rwa [sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card G : ℝ)] at h
  rw [reciprocal_law] at bound
  refine ⟨t, (le_one_div (cross_pos D x t) (mul_pos (by norm_num) (Nat.cast_pos.mpr hk))).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lower) (by norm_num : (0 : ℝ) ≤ 2)).trans bound

/-- Uniform average over the starting indices of the single cycle. -/
def meanContacts {a : G} (h : Cycle a) : ℝ :=
  (∑ y, ((2 * h.gap D y : ℕ) : ℝ)) / Fintype.card G

theorem contacts_law {a : G} (h : Cycle a) :
    meanContacts D h = 2 * (offsets D).card := by
  rw [meanContacts, ← Nat.cast_sum, h.contact_total, Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne', Nat.cast_mul, Nat.cast_ofNat]

theorem reciprocal_contacts {a : G} (h : Cycle a) (x : G) :
    meanReciprocal D x = meanContacts D h := by
  rw [reciprocal_law, contacts_law]

/-- The excess of twice the mean crossover over the flat value is the
sum of squared deviations of the realized offset frequencies. -/
theorem variance (x : G) :
    ∑ d ∈ offsets D, (frequency D d - 1 / (offsets D).card) ^ 2 =
      2 * mean D x - 1 / (offsets D).card := by
  let K : ℝ := (offsets D).card
  have hk : 0 < K := offsets_pos D
  have mass : ∑ d ∈ offsets D, frequency D d = 1 :=
    (support_sum D id rfl).trans (frequency_sum D)
  have second : ∑ d ∈ offsets D, frequency D d ^ 2 = 2 * mean D x := by
    rw [support_sum D (fun p => p ^ 2) (by simp), mean_eq]
    ring
  have constant : K * (1 / K) ^ 2 = 1 / K := by
    rw [sq, ← mul_assoc, mul_one_div_cancel hk.ne', one_mul]
  calc
    _ = ∑ d ∈ offsets D,
        (frequency D d ^ 2 - frequency D d * (2 / K) + (1 / K) ^ 2) := by
      refine sum_congr rfl fun d _ => ?_
      change (frequency D d - 1 / K) ^ 2 = _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul, sum_const, nsmul_eq_mul,
        mass, second, constant]
      change 2 * mean D x - 1 * (2 / K) + 1 / K = 2 * mean D x - 1 / K
      ring

theorem mean_floor (x : G) : 1 / (2 * (offsets D).card : ℝ) ≤ mean D x := by
  have h := sum_nonneg (s := offsets D)
    (fun d _ => sq_nonneg (frequency D d - 1 / (offsets D).card))
  rw [variance] at h
  rw [mul_comm (2 : ℝ), ← div_div]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (mean D x)]
  exact sub_nonneg.mp h

/-- Taking a reciprocal after averaging underestimates mean return length,
except in the flat case characterized below. -/
theorem inverse_mean_le {a : G} (h : Cycle a) (x : G) :
    1 / mean D x ≤ meanContacts D h := by
  rw [contacts_law]
  have pos := mul_pos (by norm_num : (0 : ℝ) < 2) (offsets_pos D)
  exact (one_div_le ((one_div_pos.mpr pos).trans_le (mean_floor D x)) pos).mpr (mean_floor D x)

/-- Equality concerns the frequencies of the realized offsets. It does
not impose equal spacing between successive occurrences of an offset. -/
theorem inverse_mean_eq_iff {a : G} (h : Cycle a) (x : G) :
    1 / mean D x = meanContacts D h ↔
      ∀ d ∈ offsets D, frequency D d = 1 / (offsets D).card := by
  rw [contacts_law, one_div, inv_eq_iff_eq_inv, ← one_div, mul_comm (2 : ℝ), ← div_div]
  have vanishes := sum_eq_zero_iff_of_nonneg (s := offsets D)
    (fun d _ => sq_nonneg (frequency D d - 1 / (offsets D).card))
  rw [variance] at vanishes
  simp only [sq_eq_zero_iff, sub_eq_zero] at vanishes
  rw [← vanishes]
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm (mean D x)]

end
end Distinctions.AccessVolume
