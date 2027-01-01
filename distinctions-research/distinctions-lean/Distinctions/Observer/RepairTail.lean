module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Residual estimates force a long local repair time

The input is a finite mixture of geometric waiting times. The squared
truncation residual on each sector is bounded by one and satisfies a
hit-weighted estimate. We verify both estimates for the triangular sine
sum on each rotation sector. The service comparison is needed at just one
integer order, so the supplier witnessing it may depend on that order.

Weighting Bernoulli's inequality by the squared residual before summing
gives a survival floor of three quarters of the required squared norm.
This argument also covers a sector with zero hit probability.
-/

noncomputable section

namespace Distinctions.Observer.RepairTail

open Finset

variable {ι : Type*} [Fintype ι] {w b r : ι → ℝ} {M : ℕ} {κ d C t p : ℝ}

/-- Probability that the first hit takes more than n local attempts. -/
def survival (w b : ι → ℝ) (n : ℕ) : ℝ := ∑ i, w i * (1 - b i) ^ n

/-- Mean first-hit count for a mixture with strictly positive hit rates. -/
def mean (w b : ι → ℝ) : ℝ := ∑ i, w i / b i

/-- The integer count at which we inspect the surviving fraction. -/
def horizon (κ : ℝ) (M : ℕ) : ℕ := ⌊κ ^ 2 * ((M : ℝ) + 1) ^ 2⌋₊

/-- Truncation order for gap d, comparison constant C and total error t. -/
def order (d C t : ℝ) : ℕ := ⌊(d / (4 * C)) / Real.sqrt t⌋₊

/-- Sector weights and conditional hit probabilities. -/
structure Spectrum (w b : ι → ℝ) : Prop where
  weight : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  hit : ∀ i, 0 ≤ b i
  bounded : ∀ i, b i ≤ 1

/-- Here r is the squared residual on a unit vector in each sector. -/
structure Residual (M : ℕ) (b r : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ r i
  bounded : ∀ i, r i ≤ 1
  decay : ∀ i, 4 * ((M : ℝ) + 1) ^ 2 * b i * r i ≤ 1

section Trigonometry

open Real

/-- Signed residual after the triangular sine sum on a rotation sector. -/
def remainder (M : ℕ) (θ : ℝ) : ℝ :=
  cos θ - ∑ i ∈ range M, (2 * ((M : ℝ) - i) / (M + 1)) *
    sin (2 * ((i : ℝ) + 1) * θ) * sin θ

/-- A cosine average keeps the formula valid even when the hit rate vanishes. -/
theorem remainder_sum (M : ℕ) (θ : ℝ) :
    ((M : ℝ) + 1) * remainder M θ =
      ∑ i ∈ range (M + 1), cos ((2 * (i : ℝ) + 1) * θ) := by
  let f (i : ℕ) := ((M : ℝ) + 1 - i) * cos ((2 * (i : ℝ) + 1) * θ)
  have h (i : ℕ) : f i - f (i + 1) = cos ((2 * (i : ℝ) + 1) * θ) +
      ((M : ℝ) + 1) * (2 * ((M : ℝ) - i) / (M + 1) *
        sin (2 * ((i : ℝ) + 1) * θ) * sin θ) := by
    have hcos : cos ((2 * (i : ℝ) + 1) * θ) - cos ((2 * ((i : ℝ) + 1) + 1) * θ) =
        2 * sin (2 * ((i : ℝ) + 1) * θ) * sin θ := by
      rw [cos_sub_cos,
        show ((2 * (i : ℝ) + 1) * θ + (2 * ((i : ℝ) + 1) + 1) * θ) / 2 =
          2 * ((i : ℝ) + 1) * θ by ring,
        show ((2 * (i : ℝ) + 1) * θ - (2 * ((i : ℝ) + 1) + 1) * θ) / 2 =
          -θ by ring, sin_neg]
      ring
    unfold f
    rw [Nat.cast_succ, ← mul_assoc ((M : ℝ) + 1), ← mul_assoc ((M : ℝ) + 1),
      mul_div_cancel₀ _ (by positivity)]
    linarith only [congrArg (fun x => ((M : ℝ) - i) * x) hcos]
  have ht := sum_range_sub' f (M + 1)
  simp only [h, sum_add_distrib] at ht
  rw [sum_range_succ (fun i : ℕ => ((M : ℝ) + 1) * _) M] at ht
  simp [f] at ht
  rw [remainder, mul_sub, mul_sum]
  linarith only [ht]

/-- Multiplication by the hit amplitude turns the cosine sum into a telescope. -/
theorem remainder_sine (M : ℕ) (θ : ℝ) :
    2 * ((M : ℝ) + 1) * sin θ * remainder M θ =
      sin (2 * ((M : ℝ) + 1) * θ) := by
  let f (i : ℕ) := sin (2 * (i : ℝ) * θ)
  have h (i : ℕ) : f (i + 1) - f i = 2 * sin θ * cos ((2 * (i : ℝ) + 1) * θ) := by
    unfold f
    rw [Nat.cast_succ, sin_sub_sin,
      show (2 * ((i : ℝ) + 1) * θ - 2 * (i : ℝ) * θ) / 2 = θ by ring,
      show (2 * ((i : ℝ) + 1) * θ + 2 * (i : ℝ) * θ) / 2 =
        (2 * (i : ℝ) + 1) * θ by ring]
  have ht := sum_range_sub f (M + 1)
  simp only [h, ← mul_sum, ← remainder_sum] at ht
  simp [f] at ht
  linarith only [ht]

omit [Fintype ι] in
/-- Both residual bounds follow from the sector formula, including at dark angles. -/
theorem rotation_residual (M : ℕ) (θ : ι → ℝ) :
    Residual M (fun i => sin (θ i) ^ 2) (fun i => remainder M (θ i) ^ 2) := by
  refine ⟨fun i => sq_nonneg _, fun i => (sq_le_one_iff_abs_le_one _).mpr ?_, fun i => ?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (M : ℝ) + 1)
    rw [← abs_of_nonneg (by positivity : 0 ≤ (M : ℝ) + 1), ← abs_mul, remainder_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun j _ => abs_cos_le_one _)).trans_eq ?_
    simp [abs_of_nonneg (by positivity : 0 ≤ (M : ℝ) + 1)]
  · have h := sin_sq_le_one (2 * ((M : ℝ) + 1) * θ i)
    rw [← remainder_sine] at h
    linarith only [h]

/-- Weights of any probability distribution yield a valid rotation spectrum. -/
theorem rotation_spectrum (θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    Spectrum w (fun i => sin (θ i) ^ 2) :=
  ⟨hw, ht, fun _ => sq_nonneg _, fun _ => sin_sq_le_one _⟩

end Trigonometry

/-- The weight of sectors with a small hit probability is itself bounded
below. The cutoff is written without division so that κ = 0 is allowed. -/
theorem slow_weight (hs : Spectrum w b) (hr : Residual M b r)
    (hk : κ ^ 2 ≤ ∑ i, w i * r i) :
    κ ^ 2 / 2 ≤ ∑ i with 2 * κ ^ 2 * ((M : ℝ) + 1) ^ 2 * b i ≤ 1, w i := by
  rw [sum_filter]
  calc
    _ ≤ (∑ i, w i * r i) - (∑ i, w i) * (κ ^ 2 / 2) := by
      rw [hs.total]
      linarith
    _ ≤ _ := by
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      split
      · exact mul_le_of_le_one_right (hs.weight i) (by linarith [hr.bounded i, sq_nonneg κ])
      · rename_i hfast
        apply mul_nonpos_of_nonneg_of_nonpos (hs.weight i)
        have hlo := mul_le_mul_of_nonneg_right (le_of_not_ge hfast) (hr.nonneg i)
        have hhi := mul_le_mul_of_nonneg_left (hr.decay i) (sq_nonneg κ)
        linarith only [hlo, hhi]

/-- A single sector loses at most κ²/4 of its squared residual by the horizon. -/
theorem sector_survival (hs : Spectrum w b) (hr : Residual M b r)
    {n : ℕ} (hn : (n : ℝ) ≤ κ ^ 2 * ((M : ℝ) + 1) ^ 2) (i : ι) :
    r i - κ ^ 2 / 4 ≤ (1 - b i) ^ n := by
  have hcost : (n : ℝ) * (b i * r i) ≤ κ ^ 2 / 4 := by
    refine (mul_le_mul_of_nonneg_right hn (mul_nonneg (hs.hit i) (hr.nonneg i))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hr.decay i) (sq_nonneg κ)]
  have hbern : 1 - (n : ℝ) * b i ≤ (1 - b i) ^ n := by
    simpa only [mul_neg, sub_eq_add_neg] using
      one_add_mul_le_pow (show -2 ≤ -b i by linarith [hs.bounded i]) n
  calc
    _ ≤ (1 - (n : ℝ) * b i) * r i := by linarith only [hcost]
    _ ≤ (1 - b i) ^ n * r i := mul_le_mul_of_nonneg_right hbern (hr.nonneg i)
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr (hs.bounded i)) n)
      (hr.bounded i)

/-- The positive tail comes from the residual bound itself and needs no mean. -/
theorem survival_lower (hs : Spectrum w b) (hr : Residual M b r)
    (hk : κ ^ 2 ≤ ∑ i, w i * r i) :
    3 * κ ^ 2 / 4 ≤ survival w b (horizon κ M) := by
  have hn : (horizon κ M : ℝ) ≤ κ ^ 2 * ((M : ℝ) + 1) ^ 2 :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ (∑ i, w i * r i) - (∑ i, w i) * (κ ^ 2 / 4) := by
      rw [hs.total]
      linarith
    _ = ∑ i, w i * (r i - κ ^ 2 / 4) := by
      simp only [mul_sub, sum_sub_distrib, sum_mul]
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (sector_survival hs hr hn i) (hs.weight i)

/-- The full squared residual yields a mean bound without rounding the horizon. -/
theorem mean_lower (hs : Spectrum w b) (hr : Residual M b r)
    (hk : κ ^ 2 ≤ ∑ i, w i * r i) (hb : ∀ i, 0 < b i) :
    4 * κ ^ 2 * ((M : ℝ) + 1) ^ 2 ≤ mean w b := by
  calc
    _ = 4 * ((M : ℝ) + 1) ^ 2 * κ ^ 2 := by ring
    _ ≤ 4 * ((M : ℝ) + 1) ^ 2 * ∑ i, w i * r i :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ _ := by
      rw [mul_sum, mean]
      refine sum_le_sum fun i _ => (le_div_iff₀ (hb i)).mpr ?_
      linarith only [mul_le_mul_of_nonneg_left (hr.decay i) (hs.weight i)]

/-- Combining a movement error e and test disturbance ε in a single
comparison. Either error may vanish. -/
theorem combine_errors {e ε c : ℝ} (he : 0 ≤ e) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (p : ℝ) (M : ℕ) :
    (4 * c + 1 + M) * Real.sqrt e + (1 + (2 + 8 / Real.sqrt p) * M) * Real.sqrt ε ≤
      (4 * c + 3 + 8 / Real.sqrt p) * ((M : ℝ) + 1) * Real.sqrt (e + ε) := by
  have h₁ := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε : e ≤ e + ε)
  have h₂ := Real.sqrt_le_sqrt (le_add_of_nonneg_left he : ε ≤ e + ε)
  refine (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * c + 1 + M))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1 + (2 + 8 / Real.sqrt p) * M))).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith only [show 0 ≤ c * M by positivity, show 0 ≤ 8 / Real.sqrt p by positivity]

/-- Gap required above the contribution from the selected route alone. -/
def gap (p δ : ℝ) : ℝ :=
  |δ| / (p - 1) * (1 / Real.sqrt 2 - 1 / Real.sqrt p)

theorem gap_pos {δ : ℝ} (hp : 2 < p) (hδ : δ ≠ 0) : 0 < gap p δ := by
  unfold gap
  have hp' : 0 < p - 1 := by linarith
  apply mul_pos (div_pos (abs_pos.mpr hδ) hp') (sub_pos.mpr _)
  exact one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt (by norm_num) hp)

/-- Given the amplitude estimate for a job attaining half service, the
combined error comparison has a constant independent of both budgets. -/
theorem service_comparison {e ε c δ m ρ : ℝ} (he : 0 ≤ e) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hp : 2 < p) (hδ : δ ≠ 0) (hm : 1 / 2 ≤ m)
    (h : Real.sqrt m ≤ 1 / Real.sqrt p + (p - 1) / |δ| *
      ((4 * c + 1 + M) * Real.sqrt e + (1 + (2 + 8 / Real.sqrt p) * M) * Real.sqrt ε +
        ρ / Real.sqrt p)) :
    gap p δ ≤ (4 * c + 3 + 8 / Real.sqrt p) * ((M : ℝ) + 1) * Real.sqrt (e + ε) +
      ρ / Real.sqrt p := by
  have hhalf := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at hhalf
  have hgap := sub_le_iff_le_add'.mpr (hhalf.trans h)
  have hp' : 0 < p - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hgap (div_pos (abs_pos.mpr hδ) hp').le
  rw [← mul_assoc, div_mul_div_cancel₀ hp'.ne', div_self (abs_ne_zero.mpr hδ), one_mul] at hmul
  exact hmul.trans (add_le_add (combine_errors he hε hc p M) le_rfl)

/-- A positive truncation order is available throughout the stated window. -/
theorem order_pos (hd : 0 < d) (hC : 0 < C) (ht : 0 < t)
    (hsmall : t ≤ (d / (4 * C)) ^ 2) : 0 < order d C t := by
  have h := Real.sqrt_le_sqrt hsmall
  rw [Real.sqrt_sq (by positivity : 0 ≤ d / (4 * C))] at h
  exact Nat.floor_pos.mpr ((le_div_iff₀ (Real.sqrt_pos_of_pos ht)).mpr (by simpa using h))

/-- Rounding the real order leaves its scaled successor between a and 2a,
where a is the chosen fraction of the required gap. -/
theorem order_bounds (hd : 0 < d) (hC : 0 < C) (ht : 0 < t)
    (hsmall : t ≤ (d / (4 * C)) ^ 2) :
    d / (4 * C) ≤ ((order d C t : ℝ) + 1) * Real.sqrt t ∧
    ((order d C t : ℝ) + 1) * Real.sqrt t ≤ 2 * (d / (4 * C)) := by
  have ht' := Real.sqrt_pos_of_pos ht
  have ha : 0 ≤ d / (4 * C) := by positivity
  have hs := Real.sqrt_le_sqrt hsmall
  rw [Real.sqrt_sq ha] at hs
  constructor
  · exact (div_le_iff₀ ht').mp (Nat.lt_floor_add_one _).le
  · have h : (order d C t : ℝ) * Real.sqrt t ≤ d / (4 * C) :=
      (le_div_iff₀ ht').mp (Nat.floor_le (by positivity))
    linarith only [h, hs]

/-- The comparison at the chosen order spends at most half the gap on error. -/
theorem residual_lower (hd : 0 < d) (hC : 0 < C) (hp : 0 < p) (ht : 0 < t)
    (hsmall : t ≤ (d / (4 * C)) ^ 2)
    (hs : Spectrum w b) (hr : Residual (order d C t) b r)
    (hcomp : d ≤ C * ((order d C t : ℝ) + 1) * Real.sqrt t +
      Real.sqrt (∑ i, w i * r i) / Real.sqrt p) :
    (Real.sqrt p * d / 2) ^ 2 ≤ ∑ i, w i * r i := by
  have h := mul_le_mul_of_nonneg_left (order_bounds hd hC ht hsmall).2 hC.le
  have hcancel := div_mul_cancel₀ d (show 4 * C ≠ 0 by positivity)
  have hgap : d / 2 ≤ Real.sqrt (∑ i, w i * r i) / Real.sqrt p := by
    linarith only [h, hcancel, hcomp]
  have hres : Real.sqrt p * d / 2 ≤ Real.sqrt (∑ i, w i * r i) := by
    linarith only [(le_div_iff₀ (Real.sqrt_pos_of_pos hp)).mp hgap]
  refine (pow_le_pow_left₀ (by positivity) hres 2).trans_eq (Real.sq_sqrt ?_)
  exact sum_nonneg fun i _ => mul_nonneg (hs.weight i) (hr.nonneg i)

/-- The continuous count before the last rounding, multiplied by the error. -/
theorem scaled_bounds (hd : 0 < d) (hC : 0 < C) (ht : 0 < t)
    (hsmall : t ≤ (d / (4 * C)) ^ 2) (κ : ℝ) :
    let L := κ ^ 2 * (d / (4 * C)) ^ 2
    let x := κ ^ 2 * ((order d C t : ℝ) + 1) ^ 2
    L ≤ x * t ∧ x * t ≤ 4 * L := by
  obtain ⟨hlo, hhi⟩ := order_bounds hd hC ht hsmall
  have hl := pow_le_pow_left₀ (by positivity) hlo 2
  have hu := pow_le_pow_left₀ (by positivity) hhi 2
  rw [mul_pow, Real.sq_sqrt ht.le] at hl hu
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg κ)]
  · linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg κ)]

/-- Both sides of the inverse-error scale hold at an integer count. -/
theorem horizon_bounds (hd : 0 < d) (hC : 0 < C) (ht : 0 < t)
    (hsmall : t ≤ (d / (4 * C)) ^ 2)
    (htime : 2 * t ≤ κ ^ 2 * (d / (4 * C)) ^ 2) :
    let L := κ ^ 2 * (d / (4 * C)) ^ 2
    let n := horizon κ (order d C t)
    L / (2 * t) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * L / t := by
  let x := κ ^ 2 * ((order d C t : ℝ) + 1) ^ 2
  obtain ⟨hlo, hhi⟩ := scaled_bounds hd hC ht hsmall κ
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
    unfold horizon
    have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le ht.le
    unfold x at h
    linarith only [h, hlo, htime]
  · apply (le_div_iff₀ ht).mpr
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ x)) ht.le).trans hhi

/-- Finite inverse-error law. The survival and mean estimates concern the
same supplier. The mean estimate only applies when all sectors are active. -/
theorem inverse_error_law (hd : 0 < d) (hC : 0 < C) (hp : 0 < p) (ht : 0 < t)
    (hsmall : t ≤ (d / (4 * C)) ^ 2)
    (htime : 2 * t ≤ (Real.sqrt p * d / 2) ^ 2 * (d / (4 * C)) ^ 2)
    (hs : Spectrum w b) (hr : Residual (order d C t) b r)
    (hcomp : d ≤ C * ((order d C t : ℝ) + 1) * Real.sqrt t +
      Real.sqrt (∑ i, w i * r i) / Real.sqrt p) :
    let κ := Real.sqrt p * d / 2
    let L := κ ^ 2 * (d / (4 * C)) ^ 2
    let n := horizon κ (order d C t)
    L / (2 * t) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * L / t ∧
    3 * κ ^ 2 / 4 ≤ survival w b n ∧
    ((∀ i, 0 < b i) → 4 * L / t ≤ mean w b) := by
  have hk := residual_lower hd hC hp ht hsmall hs hr hcomp
  obtain ⟨hlo, hhi⟩ := horizon_bounds hd hC ht hsmall htime
  refine ⟨hlo, hhi, survival_lower hs hr hk, fun hb => ?_⟩
  refine le_trans ?_ (mean_lower hs hr hk hb)
  apply (div_le_iff₀ ht).mpr
  linarith only [(scaled_bounds hd hC ht hsmall (Real.sqrt p * d / 2)).1]

/-- Specialization to a finite set of rotation angles and the two error
budgets. The remaining physical input is the stated amplitude inequality
for a supplier at the chosen truncation order. -/
theorem rotation_inverse {e ε c δ m : ℝ} (he : 0 ≤ e) (hε : 0 ≤ ε) (ht : 0 < e + ε)
    (hc : 0 ≤ c) (hp : 2 < p) (hδ : δ ≠ 0) (hm : 1 / 2 ≤ m)
    (θ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (htotal : ∑ i, w i = 1) :
    let t := e + ε
    let d := gap p δ
    let C := 4 * c + 3 + 8 / Real.sqrt p
    let M := order d C t
    let κ := Real.sqrt p * d / 2
    let L := κ ^ 2 * (d / (4 * C)) ^ 2
    let n := horizon κ M
    let b := fun i => Real.sin (θ i) ^ 2
    t ≤ (d / (4 * C)) ^ 2 → 2 * t ≤ L →
    Real.sqrt m ≤ 1 / Real.sqrt p + (p - 1) / |δ| *
      ((4 * c + 1 + M) * Real.sqrt e + (1 + (2 + 8 / Real.sqrt p) * M) * Real.sqrt ε +
        Real.sqrt (∑ i, w i * remainder M (θ i) ^ 2) / Real.sqrt p) →
    L / (2 * t) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * L / t ∧
    3 * κ ^ 2 / 4 ≤ survival w b n ∧
    ((∀ i, 0 < b i) → 4 * L / t ≤ mean w b) := by
  intro t d C M κ L n b hsmall htime h
  have hC : 0 < C := by unfold C; positivity
  exact inverse_error_law (gap_pos hp hδ) hC (by linarith : 0 < p) ht hsmall htime
    (rotation_spectrum θ hw htotal) (rotation_residual M θ)
    (service_comparison he hε hc hp hδ hm h)

end Distinctions.Observer.RepairTail
