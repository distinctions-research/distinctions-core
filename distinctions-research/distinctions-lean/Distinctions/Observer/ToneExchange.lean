module

public import Distinctions.Observer.Pace
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# Relative slips of finite frequency probes

The input is a pair of real powers per positive tone. Independent sockets
multiply powers, coherent averaging selects total frequency zero, and the
comparison retains the complex overlap with a fixed reference. On that
sector the complementary slip uses the conjugate phase.

We enumerate the surviving signs, classify exchange at the fundamental
without dividing by a possibly absent sign, and combine one exchange with
the pace equations. The conclusions concern these overlaps alone.
-/

namespace Distinctions.Observer.ToneExchange

open scoped ComplexConjugate
open Finset

noncomputable section

/-- Powers of the negative and positive slipped components, in that order. -/
def overlap (x y : ℝ) (z : ℂ) : ℂ := x * conj z + y * z

theorem overlap_im (x y : ℝ) (z : ℂ) :
    (overlap x y z).im = (y - x) * z.im := by
  simp [overlap]
  ring

theorem overlap_conj (x y : ℝ) (z : ℂ) :
    overlap x y (conj z) = conj (overlap x y z) := by
  simp [overlap]

theorem overlap_exchange_iff {z : ℂ} (hz : z.im ≠ 0) (x y : ℝ) :
    overlap x y z = overlap x y (conj z) ↔ x = y := by
  rw [overlap_conj, eq_comm, Complex.conj_eq_iff_im, overlap_im, mul_eq_zero,
    or_iff_left hz, sub_eq_zero, eq_comm]

/-- Dividing by the slip sensitivity gives the exact error conversion. -/
theorem exchange_error_iff {z : ℂ} (hz : z.im ≠ 0) (x y ε : ℝ) :
    |(overlap x y z - overlap x y (conj z)).im| ≤ ε ↔
      |y - x| ≤ ε / (2 * |z.im|) := by
  rw [le_div_iff₀ (mul_pos (by norm_num) (abs_pos.mpr hz)), Complex.sub_im,
    overlap_conj, Complex.conj_im, overlap_im, sub_neg_eq_add, ← two_mul,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_left_comm]

/-- For a pair the two surviving signs are (+,−) and (−,+).
The two inputs can have different spectra. -/
def pair (a b c d : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  overlap (a n * d n) (b n * c n) z

theorem pair_blind (a b : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    pair a b a b n z = pair a b a b n (conj z) := by
  simp [pair, overlap, mul_comm (b n) (a n), add_comm]

theorem pair_exchange_iff (a b c d : ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    pair a b c d n z = pair a b c d n (conj z) ↔ a n * d n = b n * c n :=
  overlap_exchange_iff hz _ _

def frequency (n : ℕ) (σ : Bool) : ℤ := if σ then n else -(n : ℤ)

def power (a b : ℕ → ℝ) (n : ℕ) (σ : Bool) : ℝ := if σ then a n else b n

/-- All eight sign assignments for three labeled sockets. The phase
`z` belongs to the positive tone on the last socket. -/
def triad (a b : ℕ → ℝ) (j k : ℕ) (z : ℂ) : ℂ :=
  ∑ σ : Bool, ∑ τ : Bool, ∑ υ : Bool,
    if frequency j σ + frequency k τ + frequency (j + k) υ = 0 then
      (↑(power a b j σ * power a b k τ * power a b (j + k) υ) : ℂ) *
        (if υ then z else conj z)
    else 0

variable {a b : ℕ → ℝ} {j k : ℕ} {z : ℂ}

theorem triad_eq (hj : 0 < j) (hk : 0 < k) (a b : ℕ → ℝ) (z : ℂ) :
    triad a b j k z =
      overlap (a j * a k * b (j + k)) (b j * b k * a (j + k)) z := by
  simp only [triad, Fintype.sum_bool, frequency, power, Bool.false_eq_true,
    if_true, if_false]
  simp (disch := omega) only [if_pos, if_neg, zero_add, add_zero, overlap]

/-- The product equation remains meaningful even if one sign is absent. -/
def Resonant (a b : ℕ → ℝ) (j k : ℕ) : Prop :=
  a j * a k * b (j + k) = b j * b k * a (j + k)

theorem triad_exchange_iff (hj : 0 < j) (hk : 0 < k) (hz : z.im ≠ 0) :
    triad a b j k z = triad a b j k (conj z) ↔ Resonant a b j k := by
  rw [triad_eq hj hk, triad_eq hj hk, overlap_exchange_iff hz]
  rfl

/-- With positive denominators the measured tolerance converts exactly
to a multiplicative-ratio defect. Small powers weaken the test. -/
theorem triad_ratio_error_iff (hj : 0 < j) (hk : 0 < k) (hz : z.im ≠ 0)
    (ha : 0 < a j) (hb : 0 < a k) (hc : 0 < a (j + k)) (ε : ℝ) :
    |(triad a b j k z - triad a b j k (conj z)).im| ≤ ε ↔
      |b (j + k) / a (j + k) - (b j / a j) * (b k / a k)| ≤
        ε / (2 * |z.im| * (a j * a k * a (j + k))) := by
  have hp := mul_pos (mul_pos ha hb) hc
  rw [triad_eq hj hk, triad_eq hj hk, exchange_error_iff hz,
    ← div_div ε (2 * |z.im|) (a j * a k * a (j + k)),
    le_div_iff₀ hp]
  have he : (b (j + k) / a (j + k) - (b j / a j) * (b k / a k)) *
      (a j * a k * a (j + k)) =
      a j * a k * b (j + k) - b j * b k * a (j + k) := by
    field_simp
    ring
  rw [← abs_of_pos hp, ← abs_mul, he, abs_sub_comm]

/-- Every positive tone occurs in at least one orientation. -/
structure Active (a b : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < n → 0 ≤ a n
  neg : ∀ n, 0 < n → 0 ≤ b n
  live : ∀ n, 0 < n → 0 < a n + b n

theorem Active.reverse (h : Active a b) : Active b a :=
  ⟨h.neg, h.pos, fun n hn => by rw [add_comm]; exact h.live n hn⟩

/-- The denominator is strictly positive in the chosen orientation.
The ratio can be zero or one. -/
def DetailedBalance (a b : ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∀ n : ℕ, 0 < n → 0 < a n ∧ b n = r ^ n * a n

/-- The first `n - 1` tests suffice for tone `n`. The proof never divides by
the smaller weight, nor assumes in advance that the larger sign persists. -/
theorem balance_at (hor : b 1 ≤ a 1) {n : ℕ} (hn : 0 < n)
    (hlive : ∀ i, 0 < i → i ≤ n → 0 ≤ a i ∧ 0 < a i + b i)
    (ht : ∀ k, 0 < k → k < n → Resonant a b 1 k) :
    0 < a n ∧ b n = (b 1 / a 1) ^ n * a n := by
  have ha : 0 < a 1 := by linarith [(hlive 1 (by decide) hn).2]
  have hr : b 1 / a 1 * a 1 = b 1 := div_mul_cancel₀ _ ha.ne'
  induction n, hn using Nat.le_induction with
  | base => exact ⟨ha, by rw [pow_one, hr]⟩
  | succ k hk ih =>
    obtain ⟨hak, hbk⟩ := ih (fun i hi hik => hlive i hi (by omega))
      (fun i hi hik => ht i hi (by omega))
    have he := ht k hk (by omega)
    unfold Resonant at he
    rw [Nat.add_comm 1 k, hbk] at he
    have hb : b (k + 1) = (b 1 / a 1) ^ (k + 1) * a (k + 1) := by
      apply mul_left_cancel₀ (mul_pos ha hak).ne'
      rw [he, pow_succ]
      calc
        _ = (b 1 / a 1 * a 1) * ((b 1 / a 1) ^ k * a k) * a (k + 1) := by rw [hr]
        _ = _ := by ring
    obtain ⟨hle, hl⟩ := hlive (k + 1) (by omega) le_rfl
    refine ⟨lt_of_le_of_ne hle ?_, hb⟩
    intro heq
    simp [hb, ← heq] at hl

theorem oriented_balance (h : Active a b) (hor : b 1 ≤ a 1)
    (ht : ∀ k, 0 < k → Resonant a b 1 k) : DetailedBalance a b := by
  have ha : 0 < a 1 := by linarith [h.live 1 (by decide)]
  exact ⟨b 1 / a 1, div_nonneg (h.neg 1 (by decide)) ha.le,
    (div_le_one ha).mpr hor, fun _ hn => balance_at hor hn
      (fun i hi _ => ⟨h.pos i hi, h.live i hi⟩) (fun i hi _ => ht i hi)⟩

/-- A geometric ratio passes every positive triad, including the endpoint
where all powers of the second sign vanish. -/
theorem DetailedBalance.resonant (h : DetailedBalance a b) (hj : 0 < j) (hk : 0 < k) :
    Resonant a b j k := by
  obtain ⟨r, _, _, hr⟩ := h
  unfold Resonant
  rw [(hr j hj).2, (hr k hk).2, (hr _ (Nat.add_pos_left hj k)).2, pow_add]
  ring

/-- Nonreal slips may be chosen separately at each tone. A single global
reversal is enough, including the case where the fundamental has one sign. -/
theorem detailed_balance_iff (h : Active a b) (phase : ℕ → ℂ)
    (hz : ∀ k, 0 < k → (phase k).im ≠ 0) :
    (∀ k, 0 < k → triad a b 1 k (phase k) = triad a b 1 k (conj (phase k))) ↔
    DetailedBalance a b ∨ DetailedBalance b a := by
  constructor
  · intro ht
    have he : ∀ k, 0 < k → Resonant a b 1 k :=
      fun k hk => (triad_exchange_iff (by decide) hk (hz k hk)).mp (ht k hk)
    rcases le_total (b 1) (a 1) with hor | hor
    · exact Or.inl (oriented_balance h hor he)
    · exact Or.inr (oriented_balance h.reverse hor (fun k hk => Eq.symm (he k hk)))
  · intro hb k hk
    apply (triad_exchange_iff (by decide) hk (hz k hk)).mpr
    rcases hb with hb | hb
    · exact hb.resonant (by decide) hk
    · exact Eq.symm (hb.resonant (by decide) hk)

/-- The presence of tone one rules out a higher common pace harmonic,
even if one of the two signed spectra vanishes entirely. -/
theorem pace_linear (h : Active a b) (hk : 0 < k)
    (ha : Pace.Pairing a k) (hb : Pace.Pairing b k) :
    k = 1 ∧ ∀ n : ℕ, 0 < n → a n = n * a 1 ∧ b n = n * b 1 := by
  have hd : k ∣ 1 := by
    by_cases he : a 1 = 0
    · have hp : 0 < b 1 := by simpa [he] using h.live 1 (by decide)
      exact Pace.dvd_of_active h.neg hk hb (by decide) hp.ne'
    · exact Pace.dvd_of_active h.pos hk ha (by decide) he
  have he := Nat.eq_one_of_dvd_one hd
  subst k
  refine ⟨rfl, fun n hn => ?_⟩
  constructor
  · simpa [Pace.harmonicWeights] using Pace.weight_formula h.pos hk ha hn
  · simpa [Pace.harmonicWeights] using Pace.weight_formula h.neg hk hb hn

/-- For linear spectra the isolated (1,1,2) experiment is decisive. -/
theorem linear_exchange_iff (ha : a 2 = 2 * a 1) (hb : b 2 = 2 * b 1) (hz : z.im ≠ 0) :
    triad a b 1 1 z = triad a b 1 1 (conj z) ↔ a 1 = 0 ∨ b 1 = 0 ∨ a 1 = b 1 := by
  rw [triad_exchange_iff (by decide) (by decide) hz, Resonant, show 1 + 1 = 2 by rfl,
    ha, hb, ← sub_eq_zero, show a 1 * a 1 * (2 * b 1) - b 1 * b 1 * (2 * a 1) =
      2 * (a 1 * (b 1 * (a 1 - b 1))) by ring]
  simp [mul_eq_zero, sub_eq_zero]

/-- If any imbalance is witnessed, one exchange leaves only a common
orientation. Both pace equations are hypotheses. -/
theorem pure_of_pace_exchange (h : Active a b) (hk : 0 < k)
    (ha : Pace.Pairing a k) (hb : Pace.Pairing b k) (hz : z.im ≠ 0)
    (ht : triad a b 1 1 z = triad a b 1 1 (conj z))
    (hu : ∃ n : ℕ, 0 < n ∧ a n ≠ b n) :
    (∀ n, 0 < n → a n = 0) ∨ (∀ n, 0 < n → b n = 0) := by
  obtain ⟨_, hl⟩ := pace_linear h hk ha hb
  obtain ⟨ha₂, hb₂⟩ := hl 2 (by decide)
  norm_num at ha₂ hb₂
  rcases (linear_exchange_iff ha₂ hb₂ hz).mp ht with h₁ | h₁ | h₁
  · exact Or.inl fun n hn => by rw [(hl n hn).1, h₁, mul_zero]
  · exact Or.inr fun n hn => by rw [(hl n hn).2, h₁, mul_zero]
  · obtain ⟨n, hn, hne⟩ := hu
    exact (hne (by rw [(hl n hn).1, (hl n hn).2, h₁])).elim

/-- A slip of duration `t` acts by this phase at the positive tone `n`. -/
def character (t : ℝ) (n : ℕ) : ℂ := Complex.exp (↑((n : ℝ) * t) * Complex.I)

/-- For three identical finite profiles, index by the ordered pair of
magnitudes with like signs. The three terms put the slipped socket at
the first, second, or opposite-sign position. Thus even when `j = k`
the three distinct socket choices are counted. -/
def samePulse (s : Finset ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ j ∈ s, ∑ k ∈ s, if j + k ∈ s then
    triad a b j k (conj (character t j)) +
    triad a b j k (conj (character t k)) +
    triad a b j k (character t (j + k))
  else 0

/-- Reversing the slip conjugates the complete overlap. -/
theorem samePulse_neg (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j)
    (a b : ℕ → ℝ) (t : ℝ) :
    samePulse s a b (-t) = conj (samePulse s a b t) := by
  have hc (n : ℕ) : character (-t) n = conj (character t n) := by
    simp [character, ← Complex.exp_conj]
  rw [samePulse, samePulse, map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_sum]
  refine sum_congr rfl fun k hk => ?_
  split
  · simp only [triad_eq (hs j hj) (hs k hk), hc, map_add, ← overlap_conj]
  · exact (map_zero _).symm

theorem samePulse_im (s : Finset ℕ) (hs : ∀ j ∈ s, 0 < j)
    (A B : ℝ) (w : ℕ → ℝ) (t : ℝ) :
    (samePulse s (fun n => A * w n) (fun n => B * w n) t).im =
      A * B * (A - B) * ∑ j ∈ s, ∑ k ∈ s, if j + k ∈ s then
        w j * w k * w (j + k) *
          (Real.sin (j * t) + Real.sin (k * t) - Real.sin (((j + k : ℕ) : ℝ) * t))
      else 0 := by
  rw [samePulse, Complex.im_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Complex.im_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  split
  · simp only [triad_eq (hs j hj) (hs k hk), Complex.add_im, overlap_im,
      Complex.conj_im, character, Complex.exp_ofReal_mul_I_im]
    ring
  · simp

/-- The same profile on all three sockets needs just two tones and a
quarter turn. The factor two counts the two like-signed positions. -/
theorem two_tone_quarter (A B : ℝ) (w : ℕ → ℝ) :
    (samePulse {1, 2} (fun n => A * w n) (fun n => B * w n) (Real.pi / 2)).im =
      2 * A * B * (A - B) * w 1 ^ 2 * w 2 := by
  rw [samePulse_im _ (by simp) A B]
  norm_num [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi]
  ring

theorem two_tone_exchange_iff (A B : ℝ) {w : ℕ → ℝ} (h₁ : w 1 ≠ 0) (h₂ : w 2 ≠ 0) :
    samePulse {1, 2} (fun n => A * w n) (fun n => B * w n) (Real.pi / 2) =
      samePulse {1, 2} (fun n => A * w n) (fun n => B * w n) (-(Real.pi / 2)) ↔
      A = 0 ∨ B = 0 ∨ A = B := by
  rw [samePulse_neg _ (by simp), eq_comm, Complex.conj_eq_iff_im, two_tone_quarter]
  simp [mul_eq_zero, h₁, h₂, sub_eq_zero, or_assoc]

/-- The unnormalized response of a finite weighted rule at a nonnegative
frequency. The lower bound even allows complex weights and repeated nodes. -/
def moment {ι : Type*} (s : Finset ι) (z w : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ s, w i * z i ^ n

/-- Multiplying the rule by a factor vanishing at one node removes that
node and shifts the required range of zero moments down by one. -/
theorem moment_shift {ι : Type*} [DecidableEq ι] (s : Finset ι) (z w : ι → ℂ)
    {i : ι} (hi : i ∉ s) (n : ℕ) :
    moment s z (fun j => w j * (z j - z i)) n =
      moment (insert i s) z w (n + 1) - z i * moment (insert i s) z w n := by
  unfold moment
  rw [mul_sum, ← sum_sub_distrib, sum_insert hi]
  have hz : w i * z i ^ (n + 1) - z i * (w i * z i ^ n) = 0 := by
    rw [pow_succ]
    ring
  rw [hz, zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

/-- Any rule retaining the constant mode and killing the first `m`
positive harmonics needs at least `m + 1` settings. -/
theorem moment_bound {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    (hz : ∀ i ∈ s, z i ≠ 0) (hc : moment s z w 0 ≠ 0)
    (m : ℕ) (hm : ∀ n, 0 < n → n ≤ m → moment s z w n = 0) : m < s.card := by
  classical
  induction s using Finset.induction_on generalizing w m with
  | empty => simp [moment] at hc
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi]
    cases m with
    | zero => omega
    | succ m =>
      apply Nat.succ_lt_succ
      refine ih (fun j => w j * (z j - z i))
        (fun j hj => hz j (mem_insert_of_mem hj)) ?_ m ?_
      · rw [moment_shift s z w hi, hm 1 (by omega) (by omega), zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero (hz i (mem_insert_self ..)) hc)
      · intro n hn hnm
        rw [moment_shift s z w hi, hm _ (by omega) (by omega), hm n hn (by omega)]
        simp

/-- The normalized discrete average of an integer character at `m`
equally spaced phases. -/
def grid (m : ℕ) (n : ℤ) : ℂ :=
  (∑ i ∈ range m, (Complex.exp (2 * Real.pi * Complex.I / m) ^ n) ^ i) / m

/-- Express the grid as a weighted rule with fixed nodes independent
of the harmonic being tested. -/
theorem grid_as_rule (m : ℕ) (n : ℤ) :
    grid m n = ∑ i ∈ range m, (m : ℂ)⁻¹ *
      (Complex.exp (2 * Real.pi * Complex.I / m) ^ i) ^ n := by
  rw [grid, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast]

theorem grid_eq {m : ℕ} (hm : 0 < m) (n : ℤ) :
    grid m n = if (m : ℤ) ∣ n then 1 else 0 := by
  let p : ℂ := 2 * Real.pi * Complex.I
  have hp : p ≠ 0 := by
    unfold p
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have he : Complex.exp (p / m) ^ n = 1 ↔ (m : ℤ) ∣ n := by
    rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have heq : (n : ℂ) = (m : ℂ) * (k : ℂ) := by
        apply mul_right_cancel₀ hp
        rw [← mul_div_assoc, div_eq_iff hm'] at hk
        rw [hk]
        unfold p
        ring
      exact_mod_cast heq
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      push_cast
      rw [← mul_div_assoc, div_eq_iff hm']
      unfold p
      ring
  change (∑ i ∈ range m, (Complex.exp (p / m) ^ n) ^ i) / m = _
  split
  · rename_i h
    simp [he.mpr h, hm']
  · rename_i h
    have hpow : (Complex.exp (p / m) ^ n) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast,
        ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm']
      simp [p, Complex.exp_two_pi_mul_I]
    have hsum := geom_sum_mul (Complex.exp (p / m) ^ n) m
    rw [hpow, sub_self] at hsum
    rw [(mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr (mt he.mp h)), zero_div]

/-- For the three prescribed tones (1,1,2), the only off-target totals
are ±2 and ±4. Three phases eliminate each of them. -/
theorem three_phase_filter (σ τ υ : Bool) :
    let n := frequency 1 σ + frequency 1 τ + frequency 2 υ
    grid 3 n = if n = 0 then 1 else 0 := by
  dsimp only
  rw [grid_eq (by decide)]
  cases σ <;> cases τ <;> cases υ <;> norm_num [frequency]

/-- Three copies carrying both tones have totals in the full interval
from −6 to 6. Seven phases retain exactly its zero character. -/
theorem seven_phase_filter (n : ℤ) (hl : -6 ≤ n) (hu : n ≤ 6) :
    grid 7 n = if n = 0 then 1 else 0 := by
  rw [grid_eq (by decide)]
  norm_num
  split_ifs <;> first | rfl | omega

/-- Optimality among all finite weighted rules on nonzero phase nodes
required to kill the six harmonics of either sign. -/
theorem seven_necessary {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    (hz : ∀ i ∈ s, z i ≠ 0)
    (hrule : ∀ n : ℤ, -6 ≤ n → n ≤ 6 →
      (∑ i ∈ s, w i * z i ^ n) = if n = 0 then 1 else 0) : 7 ≤ s.card := by
  apply moment_bound s z w hz _ 6
  · intro n hn hle
    simpa [moment, hn.ne'] using hrule n (by omega) (by omega)
  · simpa [moment] using (show (∑ i ∈ s, w i * z i ^ (0 : ℤ)) ≠ 0 by
      rw [hrule 0 (by decide) (by decide), if_pos rfl]
      exact one_ne_zero)

end

end Distinctions.Observer.ToneExchange
