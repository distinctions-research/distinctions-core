module

public import Distinctions.Emergence.WindowPaths
public import Distinctions.Core.FiniteProbInfo
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# The short-window expansion

`Return_and_record.md` §4, Theorem 2. A finite calibrated hidden-state
law may be arbitrary. Two half-window Poisson counts give the joint
experiment, with the path weights computed in `WindowPaths`. Removing
the first zero coefficients gives differentiable functions at zero,
so all three error estimates follow after conditioning.
-/

namespace Distinctions.Emergence.Window
open Filter Topology Asymptotics FiniteProbInfo Matrix

noncomputable section

private def series (c : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, c (n+k) * t^n

private theorem series_zero (c : ℕ → ℝ) (k : ℕ) : series c k 0 = c k := by
  unfold series
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

section PowerSeries
variable {C : ℝ} {c : ℕ → ℝ} (hC : 0 < C) (hc : ∀ n, 0 ≤ c n ∧ c n ≤ C^n)
include hC hc

omit hC in
private theorem majorant (k n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ c (n+k) * t^n ∧ c (n+k) * t^n ≤ (C*t)^n * C^k := by
  refine ⟨mul_nonneg (hc _).1 (pow_nonneg ht.le _), ?_⟩
  refine (mul_le_mul_of_nonneg_right (hc _).2 (pow_nonneg ht.le _)).trans_eq ?_
  rw [pow_add, mul_pow, mul_right_comm]

private theorem series_summable (k : ℕ) {t : ℝ} (ht : 0 < t) (h : C*t < 1) :
    Summable (fun n : ℕ => c (n+k) * t^n) :=
  Summable.of_nonneg_of_le (fun n => (majorant hc k n ht).1)
    (fun n => (majorant hc k n ht).2)
    ((summable_geometric_of_lt_one (mul_pos hC ht).le h).mul_right _)

private theorem series_step (k : ℕ) {t : ℝ} (ht : 0 < t) (h : C*t < 1) :
    series c k t = c k + series c (k+1) t * t := by
  unfold series
  rw [(series_summable hC hc k ht h).tsum_eq_zero_add, ← tsum_mul_right]
  simp only [zero_add, pow_zero, mul_one, pow_succ, ← mul_assoc, Nat.succ_add, Nat.add_succ]

private theorem series_bounds (k : ℕ) {t : ℝ} (ht : 0 < t) (h : C*t < 1) :
    c k ≤ series c k t ∧ series c k t ≤ c k + ((1-C*t)⁻¹ * C^(k+1)) * t := by
  rw [series_step hC hc k ht h]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg
      (tsum_nonneg fun n => (majorant hc (k+1) n ht).1) ht.le)
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ht.le)
    rw [← tsum_geometric_of_lt_one (mul_pos hC ht).le h, ← tsum_mul_right]
    exact (series_summable hC hc (k+1) ht h).tsum_le_tsum
      (fun n => (majorant hc (k+1) n ht).2)
      ((summable_geometric_of_lt_one (mul_pos hC ht).le h).mul_right _)

private theorem series_limit (k : ℕ) : Tendsto (series c k) (𝓝[>] 0) (𝓝 (c k)) := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h0.const_mul C)).inv₀ (by simp)
  have hu := (tendsto_const_nhds (x := c k)).add ((hl.mul_const (C^(k+1))).mul h0)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ C*t < 1 :=
    (eventually_mem_nhdsWithin).and ((h0.const_mul C).eventually_lt_const (by simp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using hu)
    (he.mono fun _ ht => (series_bounds hC hc k ht.1 ht.2).1)
    (he.mono fun _ ht => (series_bounds hC hc k ht.1 ht.2).2)

private theorem series_diff (k : ℕ) :
    DifferentiableWithinAt ℝ (series c k) (Set.Ioi 0) 0 := by
  suffices HasDerivWithinAt (series c k) (c (k+1)) (Set.Ioi 0) 0 from
    this.differentiableWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply (series_limit hC hc (k+1)).congr'
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, (h0.const_mul C).eventually_lt_const
    (by simp : C * 0 < 1)] with t ht h
  have ht' : 0 < t := ht
  rw [slope_def_field, series_zero, series_step hC hc k ht' h, sub_zero,
    add_sub_cancel_left, mul_div_cancel_right₀ _ ht'.ne']

private theorem series_factor (k : ℕ) (hz : ∀ n < k, c n = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, series c 0 t = t^k * series c k t := by
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, (h0.const_mul C).eventually_lt_const
    (by simp : C * 0 < 1)] with t ht h
  have hs := series_summable hC hc 0 ht h
  unfold series
  rw [← hs.sum_add_tsum_nat_add k, Finset.sum_eq_zero (fun i hi => by
    simp [hz i (Finset.mem_range.mp hi)]), zero_add, ← tsum_mul_left]
  exact tsum_congr fun n => by simp [pow_add]; ring

end PowerSeries

variable {H : Type*} [Fintype H] (M : Model H) (P : Law H)

/-- Average post-window acceptance under the calibrated initial law. -/
def R (e : Bool) := P.mean (M.post e)

theorem R_pos (e : Bool) : 0 < R M P e := by
  have hp : ∃ x, 0 < P.mass x := by
    by_contra! h
    have hz := Finset.sum_eq_zero (s := Finset.univ)
      (f := P.mass) (fun x _ => le_antisymm (h x) (P.nonneg x))
    rw [P.total] at hz
    norm_num at hz
  obtain ⟨x, hx⟩ := hp
  exact Finset.sum_pos' (fun y _ => mul_nonneg (P.nonneg y) (M.post_mem e y).1.le)
    ⟨x, Finset.mem_univ _, mul_pos hx (M.post_mem e x).1⟩

private def averaged (i : Fin 3) (e : Bool) (n : ℕ) :=
  P.mean fun x => coeff M i e x n

private theorem averaged_bounds (i : Fin 3) (e : Bool) (n : ℕ) :
    0 ≤ averaged M P i e n ∧ averaged M P i e n ≤ M.clock^n := by
  constructor
  · exact P.mean_nonneg _ fun x => (coeff_bounds M i e x n).1
  · refine le_trans ?_ (P.mean_const (M.clock^n)).le
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (coeff_bounds M i e x n).2 (P.nonneg _)

private theorem avg_two (i : Fin 3) :
    averaged M P i false 2 = R M P false * M.a^2 * area i := by
  simp only [averaged, R, Law.mean, two, Finset.sum_mul, mul_assoc]

private theorem avg_three (i : Fin 3) :
    averaged M P i true 3 = R M P true * area i *
      (halfWindow *ᵥ ![M.a^2 * M.u, M.a * M.v * M.b, M.u * M.b^2]) i := by
  simp only [averaged, R, Law.mean, three, Finset.sum_mul, mul_assoc]

private theorem low_two (i : Fin 3) (e : Bool) (n : ℕ) (hn : n < 2) :
    averaged M P i e n = 0 := by
  simp [averaged, below_two _ _ _ _ n hn]

private theorem low_three (i : Fin 3) (n : ℕ) (hn : n < 3) :
    averaged M P i true n = 0 := by
  simp [averaged, below_three _ _ _ n hn]

/-- Joint probability for placement i, parity e and acceptance. The
coefficient of t^n sums over every split of n epochs between halves. -/
def joint (i : Fin 3) (e : Bool) (t : ℝ) : ℝ :=
  Real.exp (-M.clock*t) * series (averaged M P i e) 0 t

def placed (i : Fin 3) (t : ℝ) := joint M P i false t + joint M P i true t

def accepted (t : ℝ) := ∑ i, placed M P i t

def placement (i : Fin 3) (t : ℝ) := placed M P i t / accepted M P t

def parity (i : Fin 3) (t : ℝ) := joint M P i true t / placed M P i t

private def reduced (i : Fin 3) (e : Bool) (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-M.clock*t) * series (averaged M P i e) k t

private def row (i : Fin 3) (t : ℝ) :=
  reduced M P i false 2 t + reduced M P i true 2 t

private def total (t : ℝ) := ∑ i, row M P i t

private theorem reduced_diff (i : Fin 3) (e : Bool) (k : ℕ) :
    DifferentiableWithinAt ℝ (reduced M P i e k) (Set.Ioi 0) 0 := by
  exact (differentiableWithinAt_const (-M.clock) |>.mul differentiableWithinAt_id).exp.mul
    (series_diff M.clock_pos (averaged_bounds M P i e) k)

private theorem row_diff (i : Fin 3) :
    DifferentiableWithinAt ℝ (row M P i) (Set.Ioi 0) 0 :=
  (reduced_diff M P i false 2).add (reduced_diff M P i true 2)

private theorem total_diff :
    DifferentiableWithinAt ℝ (total M P) (Set.Ioi 0) 0 :=
  DifferentiableWithinAt.sum (fun i _ => row_diff M P i)

private theorem row_zero (i : Fin 3) :
    row M P i 0 = R M P false * M.a^2 * area i := by
  simp [row, reduced, series_zero, avg_two, low_three M P i 2 (by decide)]

private theorem total_zero :
    total M P 0 = R M P false * M.a^2 / 2 := by
  simp [total, row_zero, area, Fin.sum_univ_succ]
  ring

private theorem row_pos (i : Fin 3) : 0 < row M P i 0 := by
  rw [row_zero]
  exact mul_pos (mul_pos (R_pos M P _) (pow_pos M.a_pos _)) (area_pos _)

private theorem total_pos : 0 < total M P 0 := by
  rw [total_zero]
  exact div_pos (mul_pos (R_pos M P _) (pow_pos M.a_pos _)) two_pos

private theorem joint_factor (i : Fin 3) (e : Bool) (k : ℕ)
    (hz : ∀ n < k, averaged M P i e n = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, joint M P i e t = t^k * reduced M P i e k t := by
  filter_upwards [series_factor M.clock_pos (averaged_bounds M P i e) k hz] with t ht
  rw [joint, reduced, ht, mul_left_comm]

private theorem placed_factor (i : Fin 3) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, placed M P i t = t^2 * row M P i t := by
  filter_upwards [joint_factor M P i false 2 (low_two M P i false),
    joint_factor M P i true 2 (low_two M P i true)] with t h₀ h₁
  rw [placed, row, h₀, h₁, mul_add]

private theorem accepted_factor :
    ∀ᶠ t : ℝ in 𝓝[>] 0, accepted M P t = t^2 * total M P t := by
  filter_upwards [placed_factor M P 0, placed_factor M P 1, placed_factor M P 2]
    with t h₀ h₁ h₂
  simp [accepted, total, Fin.sum_univ_succ, h₀, h₁, h₂, mul_add]


/-- All conditional denominators are strictly positive for sufficiently
small positive windows. -/
theorem positive (i : Fin 3) : ∀ᶠ t : ℝ in 𝓝[>] 0,
    0 < placed M P i t ∧ 0 < accepted M P t := by
  have hr := (row_diff M P i).continuousWithinAt.tendsto
  have ht := (total_diff M P).continuousWithinAt.tendsto
  filter_upwards [eventually_mem_nhdsWithin, placed_factor M P i, accepted_factor M P,
    hr.eventually_const_lt (row_pos M P i), ht.eventually_const_lt (total_pos M P)]
    with t h h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  exact ⟨mul_pos (pow_pos h _) h₃, mul_pos (pow_pos h _) h₄⟩

private theorem order_estimate (k : ℕ) {f g : ℝ → ℝ} {a : ℝ}
    (hf : ∀ᶠ t : ℝ in 𝓝[>] 0, f t = t^k * g t)
    (hg : DifferentiableWithinAt ℝ g (Set.Ioi 0) 0) (ha : g 0 = a) :
    (fun t => f t - t^k * a) =O[𝓝[>] (0 : ℝ)] fun t => t^(k+1) := by
  have h := (isBigO_refl (fun t : ℝ => t^k) (𝓝[>] 0)).mul hg.isBigO_sub
  refine h.congr' ?_ ?_
  · filter_upwards [hf] with t ht
    rw [ht, ha, mul_sub]
  · exact Eventually.of_forall fun t => by simp [pow_succ]

/-- The unconditional acceptance probability, with its cubic error. -/
theorem accepted_expansion :
    (fun t => accepted M P t - t^2 * (R M P false * M.a^2 / 2))
      =O[𝓝[>] (0 : ℝ)] fun t => t^3 :=
  order_estimate 2 (accepted_factor M P) (total_diff M P) (total_zero M P)

/-- Both early, split, both late. -/
def pi : Fin 3 → ℝ := ![1/4, 1/2, 1/4]

theorem placement_expansion (i : Fin 3) :
    (fun t => placement M P i t - pi i) =O[𝓝[>] (0 : ℝ)] fun t => t := by
  have h := (row_diff M P i).div (total_diff M P) (total_pos M P).ne'
  have hz : row M P i 0 / total M P 0 = pi i := by
    rw [row_zero, total_zero]
    have ha := M.a_pos
    have hr := R_pos M P false
    fin_cases i <;> norm_num [area, pi] <;> field_simp <;> ring
  refine h.isBigO_sub.congr' ?_ (Eventually.of_forall fun t => sub_zero t)
  filter_upwards [eventually_mem_nhdsWithin, placed_factor M P i, accepted_factor M P]
    with t ht h₁ h₂
  have ht' : 0 < t := ht
  rw [placement, h₁, h₂, hz, mul_div_mul_left _ _ (pow_ne_zero _ ht'.ne')]

/-- Slopes computed from the four local rates and the two post-window
acceptance probabilities. -/
def predicted := slopes (R M P true / R M P false) M.u M.v (M.b / M.a)

private def normalized (i : Fin 3) (t : ℝ) :=
  reduced M P i true 3 t / row M P i t

private theorem normalized_diff (i : Fin 3) :
    DifferentiableWithinAt ℝ (normalized M P i) (Set.Ioi 0) 0 :=
  (reduced_diff M P i true 3).div (row_diff M P i) (row_pos M P i).ne'

private theorem normalized_zero (i : Fin 3) : normalized M P i 0 = predicted M P i := by
  rw [normalized, row_zero, predicted,
    ← normalize_products (R_pos M P false) M.a_pos]
  simp only [reduced, mul_zero, Real.exp_zero, one_mul, series_zero, avg_three,
    Pi.smul_apply, smul_eq_mul]
  have hr := R_pos M P false
  have ha := M.a_pos
  have hi := area_pos i
  field_simp
  ring

private theorem parity_factor (i : Fin 3) : ∀ᶠ t : ℝ in 𝓝[>] 0,
    parity M P i t = t * normalized M P i t := by
  filter_upwards [eventually_mem_nhdsWithin, placed_factor M P i,
    joint_factor M P i true 3 (low_three M P i)] with t ht h₁ h₂
  have ht' : 0 < t := ht
  rw [parity, normalized, h₁, h₂, pow_succ, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ ht'.ne'), mul_div_assoc]

/-- The leading rate of an odd receiver parity, with quadratic error. -/
theorem parity_expansion (i : Fin 3) :
    (fun t => parity M P i t - t * predicted M P i) =O[𝓝[>] (0 : ℝ)] fun t => t^2 := by
  have h := parity_factor M P i
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, parity M P i t = t^1 * normalized M P i t := by
    simpa using h
  simpa using order_estimate 1 he (normalized_diff M P i) (normalized_zero M P i)

theorem parity_limit (i : Fin 3) :
    Tendsto (fun t => parity M P i t / t) (𝓝[>] 0) (𝓝 (predicted M P i)) := by
  rw [← normalized_zero]
  apply (normalized_diff M P i).continuousWithinAt.tendsto.congr'
  filter_upwards [eventually_mem_nhdsWithin, parity_factor M P i] with t ht h
  have ht' : 0 < t := ht
  rw [h, mul_div_cancel_left₀ _ ht'.ne']


/-- The three slopes defined directly from the conditional experiment. -/
def observed (i : Fin 3) := limUnder (𝓝[>] (0 : ℝ)) fun t => parity M P i t / t

theorem observed_eq : observed M P = predicted M P :=
  funext fun i => (parity_limit M P i).limUnder_eq

theorem observed_ratios :
    let q := unmix *ᵥ observed M P
    q 1 / Real.sqrt (q 0 * q 2) = M.v / M.u ∧
    Real.sqrt (q 2 / q 0) = M.b / M.a :=
  recover_ratios (div_pos (R_pos M P true) (R_pos M P false)) M.u_pos M.a_pos M.b_pos
    (observed_eq M P)

/-- A change in the receiver rate forces distinct conditional probabilities
on a fixed pair of rows for every sufficiently short positive window. -/
theorem parity_nonconstant (hne : M.v ≠ M.u) :
    ∃ i j, ∀ᶠ t : ℝ in 𝓝[>] 0, parity M P i t ≠ parity M P j t := by
  have hex : ∃ i, predicted M P i ≠ predicted M P 0 := by
    by_contra! h
    exact hne ((constant_iff (div_pos (R_pos M P true) (R_pos M P false)) M.u_pos
      (div_pos M.b_pos M.a_pos)).mp ⟨predicted M P 0, funext h⟩).2
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, 0, ?_⟩
  filter_upwards [((parity_limit M P i).sub (parity_limit M P 0)).eventually_ne
    (sub_ne_zero.mpr hi)] with t ht
  exact fun he => ht (sub_eq_zero.mpr (congrArg (fun r : ℝ => r / t) he))

/-- Probability of n epochs of a Poisson clock with mean count z. -/
def poissonMass (z : ℝ) (n : ℕ) : ℝ := Real.exp (-z) * (z^n / n.factorial)

theorem poisson_nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ poissonMass z n := by
  unfold poissonMass
  positivity

theorem poisson_hasSum (z : ℝ) : HasSum (poissonMass z) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ℝ z).mul_left (Real.exp (-z))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

private theorem averaged_sum (i : Fin 3) (e : Bool) (n : ℕ) :
    averaged M P i e n =
      (∑ l ∈ Finset.range (n+1), P.mean (fun x => both M i e x l (n-l)) /
        (l.factorial * ((n-l).factorial : ℝ))) / 2^n := by
  simp only [averaged, coeff, Law.mean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_div_assoc, ← Finset.sum_div]

/-- The grouped expression for the joint law agrees term by term with
two independent half-window Poisson counts. Given the counts, each
transition rate is divided by the clock rate. -/
theorem joint_poisson (i : Fin 3) (e : Bool) (t : ℝ) :
    joint M P i e t =
      ∑' n : ℕ, ∑ l ∈ Finset.range (n+1),
        poissonMass (M.clock*t/2) l * poissonMass (M.clock*t/2) (n-l) *
        (P.mean (fun x => both M i e x l (n-l)) / M.clock^n) := by
  rw [joint, series, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Nat.add_zero, averaged_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hs : l + (n-l) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  have h (a b c d z : ℝ) : (a * (z^l/b)) * (a * (z^(n-l)/c)) * d =
      (a*a) * (z^n/(b*c)) * d := by
    rw [show z^n = z^l * z^(n-l) by rw [← pow_add, hs]]
    ring
  rw [poissonMass, poissonMass, h, ← Real.exp_add,
    show -(M.clock*t/2) + -(M.clock*t/2) = -M.clock*t by ring, div_pow, mul_pow]
  have hc := M.clock_pos
  field_simp
  ring

private theorem sharp_bound (i : Fin 3) (e : Bool) (n : ℕ) :
    averaged M P i e n ≤ M.clock^n / n.factorial := by
  rw [averaged_sum, div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  calc
    _ ≤ ∑ l ∈ Finset.range (n+1), M.clock^n / n.factorial * n.choose l := by
      refine Finset.sum_le_sum fun l hl => ?_
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      have hb : P.mean (fun x => both M i e x l (n-l)) ≤ M.clock^n := by
        refine le_trans ?_ (P.mean_const _).le
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg _)
        simpa only [Nat.add_sub_of_le h] using (both_bounds M i e x l (n-l)).2
      refine (div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_
      have hfac : (n.choose l : ℝ) * l.factorial * (n-l).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
      have hp : (0 : ℝ) < n.factorial := by positivity
      have hp₁ : (0 : ℝ) < l.factorial := by positivity
      have hp₂ : (0 : ℝ) < (n-l).factorial := by positivity
      field_simp
      rw [← hfac]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose]; norm_num

/-- The defining series converges for every nonnegative window length. -/
theorem joint_mem (i : Fin 3) (e : Bool) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ joint M P i e t ∧ joint M P i e t ≤ 1 := by
  have h₀ (n : ℕ) := mul_nonneg (averaged_bounds M P i e n).1 (pow_nonneg ht n)
  have h₁ (n : ℕ) : averaged M P i e n * t^n ≤ (M.clock*t)^n / n.factorial := by
    rw [mul_pow, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (sharp_bound M P i e n) (pow_nonneg ht _)
  have h := NormedSpace.expSeries_div_hasSum_exp ℝ (M.clock*t)
  rw [← Real.exp_eq_exp_ℝ] at h
  have hs := Summable.of_nonneg_of_le h₀ h₁ h.summable
  have hb := hs.tsum_le_tsum h₁ h.summable
  rw [h.tsum_eq] at hb
  simp only [joint, series, Nat.add_zero]
  refine ⟨mul_nonneg (Real.exp_pos _).le (tsum_nonneg h₀),
    (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_⟩
  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

end
end Distinctions.Emergence.Window
