module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Sharp loss at a geometric retirement time

Each class has a vector of failure amplitudes given by a finite exponential
sum. Squared norms are added over the unread ages. The virtual failure at age
zero is an input to the class bound.

To control the energy at zero, remove one pole at a time with a linear filter.
Its two outputs have the same cross term, so the difference of energies
telescopes. The induction works for unequal radii. For unit phases under
geometric sampling, a sum over roots of unity attains the resulting bound.
-/

namespace Distinctions.Observer.Retirement

open Finset
open scoped ComplexConjugate

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Vector amplitudes carried by a finite family of exponential modes. -/
noncomputable def packet (s : Finset ι) (z : ι → ℂ) (c : ι → E) (n : ℕ) : E :=
  ∑ i ∈ s, z i ^ n • c i

theorem summable_packet (s : Finset ι) (z : ι → ℂ) (c : ι → E)
    (hz : ∀ i ∈ s, ‖z i‖ < 1) :
    Summable fun n => ‖packet s z c n‖ ^ 2 := by
  have hs : Summable fun n : ℕ => ∑ i ∈ s, (‖z i‖ ^ 2) ^ n * ‖c i‖ ^ 2 := by
    refine summable_sum (fun i hi => Summable.mul_right _ ?_)
    exact summable_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ (norm_nonneg _) (hz i hi)
      (by decide))
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (hs.mul_left (s.card : ℝ))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun i => z i ^ n • c i)) 2).trans ?_
  simpa [norm_smul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm n 2] using
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖z i ^ n • c i‖)

/-- A one-step identity for removing a pole. The cross terms cancel. -/
theorem filter_step (a : ℂ) (x y : E) :
    ‖x - conj a • y‖ ^ 2 - ‖a • x - y‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    norm_smul, norm_smul, Complex.norm_conj]
  ring

/-- Summing the one-step balance leaves only the boundary at time zero. -/
theorem filter_energy (a : ℂ) (u v w : ℕ → E)
    (hu : Summable fun n => ‖u n‖ ^ 2) (hv : Summable fun n => ‖v n‖ ^ 2)
    (hw : Summable fun n => ‖w n‖ ^ 2)
    (hv' : ∀ n, v n = u n - conj a • u (n + 1))
    (hw' : ∀ n, w n = a • u n - u (n + 1)) :
    (∑' n, ‖v n‖ ^ 2) = (1 - ‖a‖ ^ 2) * ‖u 0‖ ^ 2 + ∑' n, ‖w n‖ ^ 2 := by
  have hut : Summable fun n => ‖u (n + 1)‖ ^ 2 := (summable_nat_add_iff 1).mpr hu
  rw [← sub_eq_iff_eq_add, ← hv.tsum_sub hw]
  simp_rw [hv', hw', filter_step]
  rw [tsum_mul_left, hu.tsum_sub hut, hu.tsum_eq_zero_add, add_sub_cancel_right]

private theorem combine {r h x y t : ℝ} (hr : r ^ 2 ≤ 1) (hh : 0 ≤ 1 - h) (ht : 0 ≤ t)
    (hy : y ^ 2 ≤ (1 - h) * t) :
    ((1 - r ^ 2) * x + r * y) ^ 2 ≤ (1 - r ^ 2 * h) * ((1 - r ^ 2) * x ^ 2 + t) := by
  have aux : 0 ≤ (1 - h) * (r * x) ^ 2 - 2 * (r * x) * y + t := by
    by_cases hp : 0 < t
    · apply nonneg_of_mul_nonneg_right _ hp
      linear_combination (r * x) ^ 2 * hy + sq_nonneg (r * x * y - t)
    · have ht' : t = 0 := le_antisymm (le_of_not_gt hp) ht
      have hy' : y = 0 := by nlinarith
      rw [ht', hy', mul_zero, sub_zero, add_zero]
      exact mul_nonneg hh (sq_nonneg _)
  have hb := sub_nonneg.mpr hr
  linear_combination (1 - r ^ 2) * aux + r ^ 2 * hy

private theorem filter_zero (a : ℂ) (x y : E) (ha : ‖a‖ ^ 2 ≤ 1) :
    ‖x - conj a • y‖ ≤ (1 - ‖a‖ ^ 2) * ‖x‖ + ‖a‖ * ‖a • x - y‖ := by
  have he : x - conj a • y = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) • x +
      conj a • (a • x - y) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, sub_smul, one_smul, smul_sub, smul_smul, mul_comm (conj a)]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha),
    norm_smul, Complex.norm_conj]

/-- Finite exponential packets satisfy a sharp bound on their time-zero energy.
The poles can have different radii and need not be distinct. -/
theorem packet_zero (s : Finset ι) (z : ι → ℂ) (c : ι → E)
    (hz : ∀ i ∈ s, ‖z i‖ < 1) :
    ‖packet s z c 0‖ ^ 2 ≤
      (1 - ∏ i ∈ s, ‖z i‖ ^ 2) * ∑' n, ‖packet s z c n‖ ^ 2 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp [packet]
  | @insert j s hj ih =>
    let a := z j
    let b := fun i => (1 - conj a * z i)⁻¹ • c i
    let d := fun i => (a - z i) • b i
    let u := packet (insert j s) z b
    let w := packet s z d
    have ha : ‖a‖ < 1 := hz j (mem_insert_self _ _)
    have ha2 := (pow_lt_one₀ (norm_nonneg _) ha (show (2 : ℕ) ≠ 0 by decide)).le
    have hs : ∀ i ∈ s, ‖z i‖ < 1 := fun i hi => hz i (mem_insert_of_mem hi)
    have hv : ∀ n, packet (insert j s) z c n = u n - conj a • u (n + 1) := by
      intro n
      unfold u packet
      rw [smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hne : 1 - conj a * z i ≠ 0 := by
        have hlt : ‖conj a * z i‖ < 1 := by
          rw [norm_mul, Complex.norm_conj]
          exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha (hz i hi).le
        intro he
        rw [← sub_eq_zero.mp he, norm_one] at hlt
        exact lt_irrefl _ hlt
      rw [pow_succ, mul_smul, smul_comm (conj a), ← smul_sub, smul_smul,
        ← show (1 - conj a * z i) • b i = b i - (conj a * z i) • b i by
          rw [sub_smul, one_smul]]
      rw [show (1 - conj a * z i) • b i = c i from smul_inv_smul₀ hne _]
    have hw : ∀ n, w n = a • u n - u (n + 1) := by
      intro n
      unfold w u packet
      rw [smul_sum, ← sum_sub_distrib, sum_insert hj]
      have hj' : a • z j ^ n • b j - z j ^ (n + 1) • b j = 0 := by
        rw [pow_succ', mul_smul]
        exact sub_self _
      rw [hj', zero_add]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ, mul_smul, smul_comm a, ← smul_sub, ← sub_smul]
    have hwSum := summable_packet s z d hs
    have energy := filter_energy a u _ w (summable_packet _ _ _ hz)
      (summable_packet _ _ c hz) hwSum hv hw
    rw [prod_insert hj, energy, hv 0, ← show a = z j from rfl]
    have hb : 0 ≤ 1 - ∏ i ∈ s, ‖z i‖ ^ 2 :=
      sub_nonneg.mpr (prod_le_one (fun _ _ => sq_nonneg _)
        (fun i hi => (pow_lt_one₀ (norm_nonneg _) (hs i hi) (by decide)).le))
    have h0 := filter_zero a (u 0) (u (0 + 1)) ha2
    rw [← hw] at h0
    exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans
      (combine ha2 hb (tsum_nonneg (fun _ => sq_nonneg _)) (ih d hs))

/-- Unequal pole radii and multiple classes. A common lower bound h on the
products of squared radii suffices. The input e can include the unnormalized
mass of the virtual state. -/
theorem weighted_tail {κ : Type*} (t : Finset κ) (w : κ → ℝ)
    (s : κ → Finset ι) (z : κ → ι → ℂ) (c : κ → ι → E)
    {h e : ℝ} (hh : 0 ≤ h) (hh1 : h < 1)
    (hw : ∀ k ∈ t, 0 ≤ w k) (hz : ∀ k ∈ t, ∀ i ∈ s k, ‖z k i‖ < 1)
    (hp : ∀ k ∈ t, h ≤ ∏ i ∈ s k, ‖z k i‖ ^ 2)
    (he : e ≤ ∑ k ∈ t, w k * ‖packet (s k) (z k) (c k) 0‖ ^ 2) :
    e * h / (1 - h) ≤
      ∑ k ∈ t, w k * ∑' n, ‖packet (s k) (z k) (c k) (n + 1)‖ ^ 2 := by
  rw [div_le_iff₀ (sub_pos.mpr hh1)]
  refine (mul_le_mul_of_nonneg_right he hh).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw k hk)
  have h0 := (packet_zero (s k) (z k) (c k) (hz k hk)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (hp k hk) _) (tsum_nonneg (fun _ => sq_nonneg _)))
  rw [(summable_packet _ _ _ (hz k hk)).tsum_eq_zero_add] at h0
  linarith only [h0]

/-- The unnormalized energy in positive ages, valid even when a pole is zero. -/
theorem packet_tail (s : Finset ι) (z : ι → ℂ) (c : ι → E)
    (hz : ∀ i ∈ s, ‖z i‖ < 1) :
    ‖packet s z c 0‖ ^ 2 * (∏ i ∈ s, ‖z i‖ ^ 2) / (1 - ∏ i ∈ s, ‖z i‖ ^ 2) ≤
      ∑' n, ‖packet s z c (n + 1)‖ ^ 2 := by
  have h := packet_zero s z c hz
  rw [(summable_packet s z c hz).tsum_eq_zero_add] at h
  have hb : 0 ≤ 1 - ∏ i ∈ s, ‖z i‖ ^ 2 :=
    sub_nonneg.mpr (prod_le_one (fun _ _ => sq_nonneg _)
      (fun i hi => (pow_lt_one₀ (norm_nonneg _) (hz i hi) (by decide)).le))
  rcases hb.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact tsum_nonneg (fun _ => sq_nonneg _)
  rw [div_le_iff₀ hpos]
  linarith

/-- The geometric law places mass (1−q) qⁿ at age n+1. -/
noncomputable def meanLoss (q : ℝ) (v : ℕ → E) : ℝ :=
  ∑' n : ℕ, (1 - q) * q ^ n * ‖v (n + 1)‖ ^ 2

private theorem damped (s : Finset ι) (z : ι → ℂ) (c : ι → E)
    {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    ‖packet s (fun i => (Real.sqrt q : ℂ) * z i) c n‖ ^ 2 =
      q ^ n * ‖packet s z c n‖ ^ 2 := by
  have he : packet s (fun i => (Real.sqrt q : ℂ) * z i) c n =
      (Real.sqrt q : ℂ) ^ n • packet s z c n := by
    simp only [packet, smul_sum, mul_pow, mul_smul]
  rw [he, norm_smul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq]

private theorem immediate_loss (s : Finset ι) (z : ι → ℂ) (c : ι → E)
    {d : ℕ} (hd : 0 < d) (hs : s.card ≤ d) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖packet s z c 0‖ ^ 2 * ((1 - (0 : ℝ)) * 0 ^ (d - 1) / (1 - 0 ^ d)) ≤
      meanLoss 0 (packet s z c) := by
  unfold meanLoss
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  by_cases h : d = 1
  · subst d
    rcases Nat.eq_or_lt_of_le hs with hs' | hs'
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs'
      simp [packet, norm_smul, hz i (mem_singleton_self _)]
    · have hempty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs'))
      simp [hempty, packet]
  · have hne : d - 1 ≠ 0 := by omega
    simp [zero_pow hne, sq_nonneg]

/-- Geometric retirement with at most d occupied unit phases. -/
theorem geometric_lower_bound (s : Finset ι) (z : ι → ℂ) (c : ι → E)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {d : ℕ} (hd : 0 < d) (hs : s.card ≤ d)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖packet s z c 0‖ ^ 2 * ((1 - q) * q ^ (d - 1) / (1 - q ^ d)) ≤
      meanLoss q (packet s z c) := by
  rcases hq.eq_or_lt with rfl | hq
  · exact immediate_loss s z c hd hs hz
  let p := fun i => (Real.sqrt q : ℂ) * z i
  have hp : ∀ i ∈ s, ‖p i‖ = Real.sqrt q := by
    intro i hi
    simp only [p, norm_mul, hz i hi, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hp1 : ∀ i ∈ s, ‖p i‖ < 1 := by
    intro i hi
    rw [hp i hi]
    nlinarith [Real.sq_sqrt hq.le]
  have prod : (∏ i ∈ s, ‖p i‖ ^ 2) = q ^ s.card := by
    exact (prod_congr rfl (fun i hi => by rw [hp i hi, Real.sq_sqrt hq.le])).trans (prod_const q)
  have h := packet_zero s p c hp1
  rw [prod] at h
  have hd' := pow_le_pow_of_le_one hq.le hq1.le hs
  have hb := h.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hd' _)
    (tsum_nonneg (fun _ => sq_nonneg _)))
  rw [(summable_packet _ _ _ hp1).tsum_eq_zero_add] at hb
  change ‖packet s p c 0‖ ^ 2 ≤ (1 - q ^ d) *
    (‖packet s p c 0‖ ^ 2 + ∑' n, ‖packet s p c (n + 1)‖ ^ 2) at hb
  simp only [p, damped s z c hq.le, pow_zero, one_mul, pow_succ' q, mul_assoc, tsum_mul_left] at hb
  unfold meanLoss
  simp only [mul_assoc, tsum_mul_left]
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr (pow_lt_one₀ hq.le hq1 hd.ne'))]
  apply le_of_mul_le_mul_left _ hq
  have he : q * q ^ (d - 1) = q ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [show ∀ x : ℝ, q * (x * ((1 - q) * q ^ (d - 1))) = (1 - q) * x * q ^ d from
    fun x => by conv => rhs; rw [← he]
                ring]
  have h1 := sub_nonneg.mpr hq1.le
  linear_combination (1 - q) * hb

/-- If the input is a sum of eigenvectors, a fixed linear readout gives
an exponential packet. The readout can include the final operation and
projection onto the failure space. -/
theorem readout_packet {F : Type*} [AddCommGroup F] [Module ℂ F]
    (A : F →ₗ[ℂ] F) (D : F →ₗ[ℂ] E) (s : Finset ι) (z : ι → ℂ) (u : ι → F)
    (hu : ∀ i ∈ s, A (u i) = z i • u i) (n : ℕ) :
    D (A^[n] (∑ i ∈ s, u i)) = packet s z (fun i => D (u i)) n := by
  have h : A^[n] (∑ i ∈ s, u i) = ∑ i ∈ s, z i ^ n • u i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [map_smul, hu i hi, pow_succ, mul_smul]
  simp only [h, map_sum, map_smul, packet]

/-- A spectral decomposition of the input is enough. The full dimension of
the apparatus does not enter the bound. -/
theorem readout_lower_bound {F : Type*} [AddCommGroup F] [Module ℂ F]
    (A : F →ₗ[ℂ] F) (D : F →ₗ[ℂ] E) (x : F)
    (s : Finset ι) (z : ι → ℂ) (u : ι → F)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {d : ℕ} (hd : 0 < d) (hs : s.card ≤ d)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (hu : ∀ i ∈ s, A (u i) = z i • u i)
    (hx : x = ∑ i ∈ s, u i) :
    ‖D x‖ ^ 2 * ((1 - q) * q ^ (d - 1) / (1 - q ^ d)) ≤
      meanLoss q (fun n => D (A^[n] x)) := by
  have ho : (fun n => D (A^[n] x)) = packet s z (fun i => D (u i)) := by
    rw [hx]
    exact funext (readout_packet A D s z u hu)
  have h := geometric_lower_bound s z (fun i => D (u i)) hq hq1 hd hs hz
  rw [← ho] at h
  exact h

/-- Any nonnegative class weights preserve the lower bound. For probability
weights, e is a lower bound on the mean failure at the virtual age zero. -/
theorem weighted_lower_bound {κ : Type*} (t : Finset κ) (w : κ → ℝ)
    (s : κ → Finset ι) (z : κ → ι → ℂ) (c : κ → ι → E)
    {q e : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {d : ℕ} (hd : 0 < d)
    (hw : ∀ k ∈ t, 0 ≤ w k) (hs : ∀ k ∈ t, (s k).card ≤ d)
    (hz : ∀ k ∈ t, ∀ i ∈ s k, ‖z k i‖ = 1)
    (he : e ≤ ∑ k ∈ t, w k * ‖packet (s k) (z k) (c k) 0‖ ^ 2) :
    e * ((1 - q) * q ^ (d - 1) / (1 - q ^ d)) ≤
      ∑ k ∈ t, w k * meanLoss q (packet (s k) (z k) (c k)) := by
  have h : 0 ≤ (1 - q) * q ^ (d - 1) / (1 - q ^ d) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq _))
      (sub_nonneg.mpr (pow_le_one₀ hq hq1.le))
  refine (mul_le_mul_of_nonneg_right he h).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (geometric_lower_bound _ _ _ hq hq1 hd (hs k hk) (hz k hk)) (hw k hk)

/-- With weights summing to one, at least one class pays the full bound.
The weights may be chosen for this argument independently of the input law. -/
theorem worst_class {κ : Type*} (t : Finset κ) (w : κ → ℝ)
    (s : κ → Finset ι) (z : κ → ι → ℂ) (c : κ → ι → E)
    {q e : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {d : ℕ} (hd : 0 < d)
    (hw : ∀ k ∈ t, 0 ≤ w k) (hw1 : ∑ k ∈ t, w k = 1) (hs : ∀ k ∈ t, (s k).card ≤ d)
    (hz : ∀ k ∈ t, ∀ i ∈ s k, ‖z k i‖ = 1)
    (he : e ≤ ∑ k ∈ t, w k * ‖packet (s k) (z k) (c k) 0‖ ^ 2) :
    ∃ k ∈ t, e * ((1 - q) * q ^ (d - 1) / (1 - q ^ d)) ≤
      meanLoss q (packet (s k) (z k) (c k)) := by
  have ht : t.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hw1
    exact zero_ne_one hw1
  let f := fun k => meanLoss q (packet (s k) (z k) (c k))
  obtain ⟨k, hk, hmax⟩ := exists_max_image t f ht
  refine ⟨k, hk, (weighted_lower_bound t w s z c hq hq1 hd hw hs hz he).trans ?_⟩
  calc
    _ ≤ ∑ j ∈ t, w j * f k := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hmax j hj) (hw j hj)
    _ = f k := by rw [← Finset.sum_mul, hw1, one_mul]

private theorem phase_exists {d : ℕ} (hd : 0 < d) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ n : ℕ, ω ^ n = 1 ↔ d ∣ n := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / d)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : ∀ n : ℕ, ω ^ n = 1 ↔ d ∣ n := by
    intro n
    unfold ω
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      rw [← Int.natCast_dvd_natCast]
      refine ⟨k, ?_⟩
      have h : (n : ℂ) = d * (k : ℂ) := by
        apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
        rw [← mul_div_assoc, div_eq_iff hd'] at hk
        rw [hk]
        ring
      exact_mod_cast h
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      field_simp
      ring
  exact ⟨ω, Complex.norm_eq_one_of_pow_eq_one ((he d).mpr dvd_rfl) hd.ne', he⟩

private theorem cycle_sum {d : ℕ} {ω : ℂ} (hω : ∀ n : ℕ, ω ^ n = 1 ↔ d ∣ n) (n : ℕ) :
    (∑ i ∈ range d, (ω ^ i) ^ n) = if d ∣ n then (d : ℂ) else 0 := by
  have hp (i : ℕ) : (ω ^ i) ^ n = (ω ^ n) ^ i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [hp]
  split
  · next h => simp [(hω n).mpr h]
  · next h =>
    have hn : ω ^ n - 1 ≠ 0 := sub_ne_zero.mpr (mt (hω n).mp h)
    apply mul_right_cancel₀ hn
    rw [geom_sum_mul, ← pow_mul, (hω _).mpr (dvd_mul_left _ _), sub_self, zero_mul]

omit [InnerProductSpace ℂ E] in
/-- A periodic return supported at multiples of d realizes the geometric factor. -/
theorem cycle_loss {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (x : E) (v : ℕ → E) (hv : ∀ n, v n = if d ∣ n then x else 0) :
    meanLoss q v = ‖x‖ ^ 2 * ((1 - q) * q ^ (d - 1) / (1 - q ^ d)) := by
  let f := fun n : ℕ => (1 - q) * q ^ n * ‖v (n + 1)‖ ^ 2
  let g := fun k : ℕ => d * k + (d - 1)
  have hg (k : ℕ) : g k + 1 = d * (k + 1) := by
    unfold g
    rw [Nat.add_assoc, Nat.sub_add_cancel hd, Nat.mul_succ]
  have hi : Function.Injective g := by
    intro j k hjk
    exact Nat.mul_left_cancel hd (Nat.add_right_cancel hjk)
  have hs : Function.support f ⊆ Set.range g := by
    intro n hn
    have hn' : d ∣ n + 1 := by
      by_contra hn'
      exact hn (by simp [f, hv, hn'])
    obtain ⟨k, hk⟩ := hn'
    cases k with
    | zero => simp at hk
    | succ k => exact ⟨k, Nat.add_right_cancel ((hg k).trans hk.symm)⟩
  have ht (k : ℕ) : f (g k) = (1 - q) * q ^ (d - 1) * ‖x‖ ^ 2 * (q ^ d) ^ k := by
    have hdiv : d ∣ g k + 1 := ⟨k + 1, hg k⟩
    simp only [f, hv, if_pos hdiv]
    rw [show g k = d * k + (d - 1) from rfl, pow_add, pow_mul]
    ring
  change (∑' n, f n) = _
  rw [← hi.tsum_eq hs]
  simp_rw [ht]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hq _) (pow_lt_one₀ hq hq1 hd.ne'),
    div_eq_mul_inv]
  ring

/-- The sharp constant is attained within the same d-mode model. -/
theorem geometric_attained {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (x : E) :
    ∃ (z : ℕ → ℂ) (c : ℕ → E), (∀ i ∈ range d, ‖z i‖ = 1) ∧
      (∀ n, packet (range d) z c n = if d ∣ n then x else 0) ∧
      meanLoss q (packet (range d) z c) =
        ‖x‖ ^ 2 * ((1 - q) * q ^ (d - 1) / (1 - q ^ d)) := by
  obtain ⟨ω, hu, hω⟩ := phase_exists hd
  let z := fun i : ℕ => ω ^ i
  let c := fun _ : ℕ => (d : ℂ)⁻¹ • x
  have hp (n : ℕ) : packet (range d) z c n = if d ∣ n then x else 0 := by
    unfold packet z c
    rw [← sum_smul, cycle_sum hω]
    split
    · exact smul_inv_smul₀ (by exact_mod_cast hd.ne') x
    · exact zero_smul _ _
  exact ⟨z, c, fun i _ => by simp [z, norm_pow, hu], hp, cycle_loss hd hq hq1 x _ hp⟩

end Distinctions.Observer.Retirement
