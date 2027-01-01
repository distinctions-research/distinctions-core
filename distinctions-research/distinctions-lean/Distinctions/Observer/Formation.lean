module

public import Distinctions.Core.FiniteProbInfo
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# How a squared Hellinger bound controls relative entropy

An alphabet can grow from visit to visit. The bound uses only a second
moment of the likelihood ratio, with no minimum atom size. The same
tangent to the logarithm works on every atom and at every visit.
-/

noncomputable section
namespace Distinctions.Observer.Formation

open Real Finset Set Filter Topology
open Distinctions.FiniteProbInfo

/-- Below likelihood one the multiplier two suffices. -/
private theorem small_ratio {y : ℝ} (hy : 0 < y) (h : y ≤ 1) :
    2 * y^2 * log y - y^2 + 1 ≤ (y - 1)^2 * 2 := by
  let f (t : ℝ) := 3 * t^2 - 4 * t + 1 - 2 * t^2 * log t
  have dh (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (4 * (t - 1 - t * log t)) t := by
    have i := hasDerivAt_id' t
    convert ((((i.pow 2).const_mul 3).sub (i.const_mul 4)).add_const 1).sub
      (((i.pow 2).const_mul 2).mul (hasDerivAt_log ht.ne')) using 1
    field_simp
    ring
  have hm : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
      (fun t ht => (dh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dh t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have hp : 0 < t := interior_subset ht
    have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hp.le
    rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hl
    linarith
  have hf := hm hy (zero_lt_one : (0:ℝ)<1) h
  simp only [f, log_one] at hf
  linarith

/-- Above likelihood one the multiplier grows logarithmically. -/
private theorem large_ratio {y : ℝ} (h : 1 ≤ y) :
    2 * y^2 * log y - y^2 + 1 ≤ (y - 1)^2 * (2 + 2 * log y) := by
  let f (t : ℝ) := 3 * t^2 - 4 * t + 1 - 2 * (2*t - 1) * log t
  have dh (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (6*t - 8 + 2/t - 4*log t) t := by
    have i := hasDerivAt_id' t
    convert ((((i.pow 2).const_mul 3).sub (i.const_mul 4)).add_const 1).sub
      ((((i.const_mul 2).sub_const 1).const_mul 2).mul (hasDerivAt_log ht.ne')) using 1
    field_simp
    ring
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun t ht => (dh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dh t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have hp : 0 < t := interior_subset ht
    have hg : 0 ≤ 2*t - 4 + 2/t := by
      field_simp
      exact div_nonneg (by nlinarith [sq_nonneg (t-1)]) hp.le
    linarith [log_le_sub_one_of_pos hp]
  have hf := hm (zero_lt_one : (0:ℝ)<1) (zero_lt_one.trans_le h) h
  simp only [f, log_one] at hf
  linarith

theorem ratio_bound {r : ℝ} (hr : 0 ≤ r) :
    r * log r - r + 1 ≤ (√r - 1)^2 * (2 + log (max 1 r)) := by
  rcases hr.eq_or_lt with h | h
  · rw [← h]
    norm_num
  rcases le_total r 1 with h₁ | h₁
  · have hs := small_ratio (sqrt_pos.mpr h) (by simpa using sqrt_le_sqrt h₁)
    rw [sq_sqrt hr, log_sqrt hr] at hs
    rw [max_eq_left h₁, log_one]
    linarith
  · have hs := large_ratio (y := √r) (by simpa using sqrt_le_sqrt h₁)
    rw [sq_sqrt hr, log_sqrt hr] at hs
    rw [max_eq_right h₁]
    linarith


private theorem atom_tangent {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) :
    r * log r - r + 1 ≤
      (1 + log c) * (√r - 1)^2 + (1 + r^2) / c := by
  have hp : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have hl := log_le_sub_one_of_pos (div_pos hp hc)
  rw [log_div hp.ne' hc.ne'] at hl
  have hm : (√r - 1)^2 * max 1 r ≤ 1 + r^2 := by
    rcases le_total r 1 with h | h
    · rw [max_eq_left h, mul_one]
      have ht : √r ≤ 1 := by simpa using sqrt_le_sqrt h
      nlinarith [sq_nonneg r, sqrt_nonneg r]
    · rw [max_eq_right h]
      have ht : 1 ≤ √r := by simpa using sqrt_le_sqrt h
      have he : (√r - 1)^2 ≤ r := by nlinarith [sq_sqrt hr]
      nlinarith [mul_le_mul_of_nonneg_right he hr]
  refine (ratio_bound hr).trans ?_
  have he := mul_le_mul_of_nonneg_left hl (sq_nonneg (√r - 1))
  rw [mul_sub, mul_sub, ← mul_div_assoc] at he
  linarith [div_le_div_of_nonneg_right hm hc.le]

variable {Ω : Type*} [Fintype Ω]

/-- Squared Hellinger distance, with no factor of a half. -/
def loss (P Q : Law Ω) : ℝ := ∑ i, (√(P.mass i) - √(Q.mass i))^2

/-- Second moment under Q of the likelihood ratio P/Q. -/
def moment (P Q : Law Ω) : ℝ := ∑ i, P.mass i ^ 2 / Q.mass i

private theorem weight_tangent {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) (hc : 0 < c) :
    p * log (p / q) - p + q ≤
      (1 + log c) * (√p - √q)^2 + (q + p^2 / q) / c := by
  rcases hq.eq_or_lt with h | h
  · have hp0 := hp.eq_or_lt.resolve_right (fun ht => (hs ht).ne' h.symm)
    simp [← h, ← hp0]
  have hw := mul_le_mul_of_nonneg_left (atom_tangent (div_nonneg hp hq) hc) hq
  have he : q * (√(p / q) - 1)^2 = (√p - √q)^2 := by
    rw [sqrt_div hp, div_sub_one (sqrt_ne_zero'.mpr h), div_pow, sq_sqrt hq,
        mul_div_cancel₀ _ h.ne']
  rw [mul_add, mul_sub, ← mul_assoc, mul_div_cancel₀ _ h.ne', mul_one,
    mul_add, mul_left_comm q (1+log c), he, ← mul_div_assoc, mul_add, mul_one,
    show q * (p/q)^2 = p^2/q by field_simp; ring] at hw
  exact hw

/-- A single logarithm tangent replaces two applications of Jensen.
The choice of c may be postponed until all letters have been added. -/
theorem kl_tangent (P Q : Law Ω) (hs : P.Supported Q) {c : ℝ} (hc : 0 < c) :
    P.kl Q hs ≤ (1 + log c) * loss P Q + (1 + moment P Q) / c := by
  have hw := sum_le_sum (s := univ) fun i _ =>
    weight_tangent (P.nonneg i) (Q.nonneg i) (hs i) hc
  rw [sum_add_distrib, sum_sub_distrib, P.total, Q.total, sub_add_cancel,
      sum_add_distrib, ← mul_sum, ← Finset.sum_div, sum_add_distrib, Q.total] at hw
  exact hw

/-- Linear bounds that survive averaging, with slope determined after the fact. -/
def Envelope (K z x : ℝ) : Prop :=
  ∀ c : ℝ, 1 ≤ c → x ≤ (1 + log c) * z + K / c

variable {K z x : ℝ}

/-- An upper bound on the loss or moment suffices. -/
theorem envelope (P Q : Law Ω) (hs : P.Supported Q)
    (hl : loss P Q ≤ z) (hm : 1 + moment P Q ≤ K) :
    Envelope K z (P.kl Q hs) := by
  intro c hc
  have hp := zero_lt_one.trans_le hc
  exact (kl_tangent P Q hs hp).trans (add_le_add
    (mul_le_mul_of_nonneg_left hl (add_nonneg zero_le_one (log_nonneg hc)))
    (div_le_div_of_nonneg_right hm hp.le))

/-- Optimize the common tangent. At zero budget the right hand side is zero. -/
theorem Envelope.bound (h : Envelope K z x) (hK : 0 ≤ K) (hz : 0 ≤ z) :
    x ≤ z * (2 + log (1 + K/z)) := by
  rcases hz.eq_or_lt with h0 | hp
  · subst z
    rw [zero_mul]
    by_contra! hx
    have h₁ : 1 ≤ 1 + K/x := le_add_of_nonneg_right (div_nonneg hK hx.le)
    have h₂ := h _ h₁
    rw [mul_zero, zero_add, le_div_iff₀ (zero_lt_one.trans_le h₁), mul_add,
      mul_div_cancel₀ _ hx.ne'] at h₂
    linarith
  have h₁ : 1 ≤ 1 + K/z := le_add_of_nonneg_right (div_nonneg hK hp.le)
  have h₂ : K/(1+K/z) ≤ z := by
    rw [div_le_iff₀ (zero_lt_one.trans_le h₁), mul_add, mul_div_cancel₀ _ hp.ne']
    linarith
  linarith [h _ h₁]

/-- The finite relative entropy estimate needs no positive lower bound on
atom sizes. The only support requirement is P absolutely continuous in Q. -/
theorem kl_le_loss (P Q : Law Ω) (hs : P.Supported Q) :
    P.kl Q hs ≤ loss P Q * (2 + log (1 + (1 + moment P Q)/loss P Q)) :=
  (envelope P Q hs le_rfl le_rfl).bound
    (add_nonneg zero_le_one (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (Q.nonneg i)))
    (sum_nonneg fun _ _ => sq_nonneg _)

/-- Average a collection of bounds with one tangent parameter. -/
theorem Envelope.average {I : Type*} [Fintype I] (w : Law I) {Z X : I → ℝ}
    (h : ∀ i, Envelope K (Z i) (X i)) (hz : w.mean Z ≤ z) (hx : x ≤ w.mean X) :
    Envelope K z x := by
  intro c hc
  have hu : w.mean X ≤ w.mean (fun i => (1+log c) * Z i + K/c) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i c hc) (w.nonneg i)
  rw [Law.mean_add, Law.mean_const, Law.mean_scale] at hu
  exact (hx.trans hu).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hz (add_nonneg zero_le_one (log_nonneg hc))) _)

/-- Entropy rigidity. The incoming and outgoing entropy densities may
be indexed by any sequence of blocks. -/
theorem Envelope.rigidity {ι : Type*} {l : Filter ι} {Z X : ι → ℝ}
    (hK : 0 ≤ K) (h : ∀ n, Envelope K (Z n) (X n)) (hx : ∀ n, 0 ≤ X n)
    (hz : Tendsto Z l (𝓝 0)) : Tendsto X l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (hx n)
  intro b hb
  let c := 1 + K/b
  have hc : 1 ≤ c := le_add_of_nonneg_right (div_nonneg hK hb.le)
  have hk : K/c < b := by
    rw [div_lt_iff₀ (zero_lt_one.trans_le hc)]
    dsimp [c]
    rw [mul_add, mul_div_cancel₀ _ hb.ne']
    linarith
  have ht : Tendsto (fun n => (1+log c) * Z n + K/c) l (𝓝 (K/c)) := by
    simpa using (hz.const_mul (1+log c)).add_const (K/c)
  exact (ht.eventually (gt_mem_nhds hk)).mono fun n hn => (h n c hc).trans_lt hn

/-- Spectral comparison for a chain. Every visit can use a different
alphabet. The recovery estimate supplies the squared Hellinger loss bound.
The comparison of processed spectators supplies the mean drop bound. -/
theorem chain {I : Type*} [Fintype I] (w : Law I)
    {S : I → Type*} [∀ i, Fintype (S i)] (P Q : ∀ i, Law (S i))
    (hs : ∀ i, (P i).Supported (Q i)) {C d g : ℝ} {G : I → ℝ}
    (hm : ∀ i, moment (P i) (Q i) ≤ d^2)
    (hl : ∀ i, loss (P i) (Q i) ≤ C * G i) (hC : 0 ≤ C)
    (hg : w.mean G ≤ g) (hx : x ≤ w.mean (fun i => (P i).kl (Q i) (hs i))) :
    Envelope (1+d^2) (C*g) x := by
  refine Envelope.average w (Z := fun i => C * G i) (fun i =>
    envelope (P i) (Q i) (hs i) (hl i) (by linarith [hm i])) ?_ hx
  rw [Law.mean_scale]
  exact mul_le_mul_of_nonneg_left hg hC
end Distinctions.Observer.Formation
