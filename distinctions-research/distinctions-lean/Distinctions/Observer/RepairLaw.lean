module

public import Distinctions.Observer.LocalRepair
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Error budgets force a finite delay in local repair

Use a subnormalized launch x for the missed route. Its norm already
includes the route amplitude. One ordinary false job and its delayed
variant suffice. There is no requirement to complete the delayed job.
Only the absence of a large wrong output is tested there.

The count is the number of hypothetical attempts with local checks.
Nothing in the proof equates it to elapsed time, work or heat.
-/

noncomputable section
namespace Distinctions.Observer.RepairLaw

open Finset PreservedTest Alternating LocalRepair

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Output amplitudes can already include several orthogonal suboutcomes.
The two conditions test only inputs with a definite yes or a definite no. -/
structure Protects (K : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (a : ℝ) : Prop where
  sectors : ∃ T : F →ₗ[ℝ] F, T.IsSymmetric ∧ Sharp T ∧
    (∀ x, P x = x → ‖K x - T (K x)‖ ^ 2 ≤ a^2 * ‖x‖ ^ 2) ∧
    (∀ x, P x = 0 → ‖T (K x)‖ ^ 2 ≤ a^2 * ‖x‖ ^ 2)

variable {P : E →ₗ[ℝ] E} {K : E →ₗ[ℝ] F} {a u c d : ℝ}

theorem tracks (hp : Sharp P) (ha : 0 ≤ a) (h : Protects K P a) :
    Tracks K P a := by
  obtain ⟨T, hs, ht, yes, no⟩ := h.sectors
  refine ⟨T, hs, ?_, ?_⟩
  · intro y
    nlinarith [ht.split y, sq_nonneg ‖y - T y‖, norm_nonneg y]
  · intro y
    have hd := ht.split (K (P y) - T (K y))
    rw [map_sub, ht.idem, show K (P y) - T (K y) - (T (K (P y)) - T (K y)) =
      K (P y) - T (K (P y)) by abel, norm_sub_rev (T (K (P y)))] at hd
    have hn := no (y - P y) (by rw [map_sub, hp.idem, sub_self])
    rw [map_sub K, map_sub T] at hn
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ a * ‖y‖)).mp
    rw [mul_pow, ← hd, ← hp.split y, mul_add]
    exact add_le_add hn (yes _ (hp.idem _)) |>.trans_eq (add_comm _ _)

/-- The two jobs use the same move operator. Their difference isolates
one missed route. The present test P isolates its ready part. -/
structure Comparison (K : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (S : E ≃ₗᵢ[ℝ] E)
    (x : E) (u : ℝ) : Prop where
  jobs : ∃ normal late : E, ‖normal‖ ≤ 1 ∧ P normal = P (S x) ∧
    late - normal = S (S x) - S x ∧ ‖K normal‖ ≤ u ∧ ‖K late‖ ≤ u

def detuning (c : ℝ) : ℝ := 4*c^2 - 2*c - 1

variable {S : E ≃ₗᵢ[ℝ] E} {x : E}

/-- Both comparisons refer to the very same route. -/
theorem job_bounds (h : Comparison K P S x u) (ha : 0 ≤ a) (hP : Tracks K P a) :
    ‖K (P (S x))‖ ≤ u + a ∧ ‖K (S (S x) - S x)‖ ≤ 2*u := by
  obtain ⟨v, w, hv, hp, he, hn, hl⟩ := h.jobs
  rw [← hp, ← he, map_sub]
  exact ⟨(track_norm P hP v).trans (add_le_add hn (mul_le_of_le_one_right ha hv)),
    (norm_sub_le _ _).trans (by linarith)⟩

theorem timed_identity (S : E ≃ₗᵢ[ℝ] E) (stroke : ∀ y, S y + S.symm y = (2*c) • y) (x : E) :
    detuning c • S x = (2*c) • (S (S x) - S x) + S.symm x := by
  have hh := stroke (S x)
  rw [S.symm_apply_apply] at hh
  rw [eq_sub_of_add_eq hh, eq_sub_of_add_eq' (stroke x), detuning,
    smul_sub, smul_sub, smul_smul, sub_smul, sub_smul, one_smul,
    show 4*c^2 = 2*c*(2*c) by ring]
  abel

theorem timing (stroke : ∀ y, S y + S.symm y = (2*c) • y)
    (hl : ‖K (S (S x) - S x)‖ ≤ 2*u) :
    |detuning c| * ‖K (S x)‖ ≤ 4 * |c| * u + ‖K (S.symm x)‖ := by
  rw [← Real.norm_eq_abs, ← norm_smul, ← map_smul, timed_identity S stroke,
    map_add, map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg c)]

/-- A single missed route carrying twice the gap d forces a finite
tail. The number of attempts can be any even number in the window. -/
theorem finite_tail (stroke : ∀ y, S y + S.symm y = (2*c) • y)
    (hp : Sharp P) (hx : P x = 0) (hu : ‖x‖ ≤ 1) (hk : ∀ t, ‖K t‖ ≤ ‖t‖)
    (ha : 0 ≤ a) (hP : Protects K P a) (hJ : Protects K (nextTest P S) a)
    (h : Comparison K P S x u) (hd : 0 < d)
    (hmove : 2*d ≤ |detuning c| * ‖K (S x)‖) (ht : 4 * |c| * u ≤ d)
    (n : ℕ) (hn : (u + 5*a) * √(n : ℝ) ≤ d^2/2) :
    d/2 ≤ ‖Successor.survivor P S x (2*n)‖ := by
  have h₀ := tracks hp ha hP
  have h₁ := tracks (next_sharp P S hp) ha hJ
  obtain ⟨hb, hl⟩ := job_bounds h ha h₀
  have hv : d ≤ ‖K (S.symm x)‖ := by linarith [timing stroke hl]
  have hf := two_tests P S stroke hp hx hu hk ha h₀ h₁ n
  have hcost : (‖K (P (S x))‖ + 4*a) * √(n : ℝ) ≤ d^2/2 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith : ‖K (P (S x))‖ + 4*a ≤ u+5*a)
      (Real.sqrt_nonneg _)) hn
  apply le_of_mul_le_mul_left _ (hd.trans_le hv)
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 2*‖K (S.symm x)‖ + d by positivity)]

theorem window {n : ℕ} (h : 104 * (n : ℝ) * (u^2 + a^2) ≤ d^4) :
    (u + 5*a) * √(n : ℝ) ≤ d^2/2 := by
  have he : ((u + 5*a) * √(n : ℝ))^2 ≤ (d^2/2)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (5*u-a))]
  exact (le_abs_self _).trans (by simpa [abs_of_nonneg (by positivity : 0 ≤ d^2/2)] using
    (sq_le_sq.mp he))

/-- Tail sum through the specified age. For a normalized first-hit
experiment this is the expected count truncated at N. -/
def duration (P : E →ₗ[ℝ] E) (S : E ≃ₗᵢ[ℝ] E) (x : E) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, ‖Successor.survivor P S x j‖ ^ 2

theorem decreasing (hp : Sharp P) (S : E ≃ₗᵢ[ℝ] E) (x : E) :
    Antitone (fun j => ‖Successor.survivor P S x j‖ ^ 2) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [show Successor.survivor P S x (n+1) = step P S (Successor.survivor P S x n) from
    Function.iterate_succ_apply' (step P S) n (x-P x)]
  have hb := hp.split (S (Successor.survivor P S x n))
  rw [S.norm_map] at hb
  unfold step reject
  linarith [sq_nonneg ‖P (S (Successor.survivor P S x n))‖]

theorem duration_floor (hp : Sharp P) (S : E ≃ₗᵢ[ℝ] E) (x : E) (n : ℕ) :
    (n : ℝ) * ‖Successor.survivor P S x n‖ ^ 2 ≤ duration P S x n := by
  have h := sum_le_sum (s := range n) fun j hj =>
    decreasing hp S x (mem_range.mp hj).le
  simpa only [duration, sum_const, card_range, nsmul_eq_mul] using h

/-- Integer window with no hidden limiting constants. -/
theorem choose_window {t : ℝ} (ht : 0 < t) (hs : 104*t ≤ d^4) :
    ∃ n : ℕ, d^4/(104*t) ≤ ((2*n : ℕ) : ℝ) ∧ 104*(n : ℝ)*t ≤ d^4 := by
  let v := d^4/(104*t)
  have hv : 1 ≤ v := (one_le_div (by positivity)).mpr hs
  have hlo : (1 : ℝ) ≤ ↑⌊v⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hv
  refine ⟨⌊v⌋₊, ?_, ?_⟩
  · push_cast
    change v ≤ _
    linarith [Nat.lt_floor_add_one v]
  · have h := (le_div_iff₀ (by positivity : 0 < 104*t)).mp
      (show (⌊v⌋₊ : ℝ) ≤ d^4/(104*t) from Nat.floor_le (by linarith : 0 ≤ v))
    linarith

/-- A uniform finite tail estimate controls the entire truncated mean. -/
theorem from_window (hp : Sharp P) (S : E ≃ₗᵢ[ℝ] E) (x : E) (hd : 0 < d)
    (pos : 0 < u^2 + a^2) (small : 104*(u^2+a^2) ≤ d^4)
    (tail : ∀ n : ℕ, (u + 5*a) * √(n : ℝ) ≤ d^2/2 →
      d/2 ≤ ‖Successor.survivor P S x (2*n)‖) :
    ∃ N : ℕ, d^4/(104*(u^2+a^2)) ≤ (N : ℝ) ∧
      d^2/4 ≤ ‖Successor.survivor P S x N‖ ^ 2 ∧
      d^6/(416*(u^2+a^2)) ≤ duration P S x N := by
  obtain ⟨n, hn, hl⟩ := choose_window pos small
  have hb := tail n (window hl)
  have hs : d^2/4 ≤ ‖Successor.survivor P S x (2*n)‖ ^ 2 := by
    linarith [pow_le_pow_left₀ (by positivity) hb 2]
  refine ⟨2*n, hn, hs, le_trans ?_ (duration_floor hp S x (2*n))⟩
  have he : d^6/(416*(u^2+a^2)) = d^4/(104*(u^2+a^2)) * (d^2/4) := by
    field_simp
    ring
  rw [he]
  exact mul_le_mul hn hs (by positivity) (by positivity)

/-- An inverse-error number of attempts carries a fixed positive
probability of continued waiting. The duration lower bound uses just
this finite prefix, so permanently dark components are allowed. -/
theorem inverse_error (stroke : ∀ y, S y + S.symm y = (2*c) • y)
    (hp : Sharp P) (hx : P x = 0) (hu : ‖x‖ ≤ 1) (hk : ∀ t, ‖K t‖ ≤ ‖t‖)
    (ha : 0 ≤ a) (hP : Protects K P a) (hJ : Protects K (nextTest P S) a)
    (h : Comparison K P S x u) (hd : 0 < d)
    (hmove : 2*d ≤ |detuning c| * ‖K (S x)‖) (ht : 4 * |c| * u ≤ d)
    (pos : 0 < u^2 + a^2) (small : 104*(u^2 + a^2) ≤ d^4) :
    ∃ N : ℕ, d^4/(104*(u^2+a^2)) ≤ (N : ℝ) ∧
      d^2/4 ≤ ‖Successor.survivor P S x N‖ ^ 2 ∧
      d^6/(416*(u^2+a^2)) ≤ duration P S x N := by
  exact from_window hp S x hd pos small (finite_tail stroke hp hx hu hk ha hP hJ h hd hmove ht)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A single well-served job supplies a large missed contribution.
The index runs over missed routes only. -/
theorem route {scale threshold : ℝ} (K : E →ₗ[ℝ] F) (miss : ι → E) (hit : E)
    (hk : ∀ y, ‖K y‖ ≤ ‖y‖) {goal b : ℝ} (hh : ‖hit‖ ≤ b)
    (hs : goal ≤ ‖K (hit + ∑ i, miss i)‖)
    (gap : (Fintype.card ι : ℝ) * threshold ≤ |scale| * (goal-b)) :
    ∃ i, threshold ≤ |scale| * ‖K (miss i)‖ := by
  rw [map_add, map_sum] at hs
  have hu := hs.trans ((norm_add_le _ _).trans (add_le_add ((hk hit).trans hh)
    (norm_sum_le _ _)))
  by_contra! h
  have hl := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hl
  exact (not_le.mpr hl) (gap.trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)))

/-- The native three-route stroke is off resonance. -/
theorem native_positive (hc : c^2 = 2/3) : 0 < detuning c := by
  unfold detuning
  nlinarith [sq_nonneg (6*c-5)]

/-- From one well-served normal job and its ordinary and late comparison
jobs to a slow supplier. All branch vectors carry their actual weights.
For p equal branches use p−1 missed indices, b = 1/√p and goal = 1/√2. -/
theorem service (P : ι → E →ₗ[ℝ] E) (S : ι → E ≃ₗᵢ[ℝ] E) (x : ι → E)
    (stroke : ∀ i y, S i y + (S i).symm y = (2*c) • y)
    (hp : ∀ i, Sharp (P i)) (hx : ∀ i, P i (x i) = 0) (hu : ∀ i, ‖x i‖ ≤ 1)
    (K : E →ₗ[ℝ] F) (hk : ∀ t, ‖K t‖ ≤ ‖t‖) (ha : 0 ≤ a)
    (hP : ∀ i, Protects K (P i) a) (hJ : ∀ i, Protects K (nextTest (P i) (S i)) a)
    (h : ∀ i, Comparison K (P i) (S i) (x i) u) (hit : E) {goal b : ℝ}
    (hh : ‖hit‖ ≤ b) (hs : goal ≤ ‖K (hit + ∑ i, S i (x i))‖)
    (hd : 0 < d) (gap : (Fintype.card ι : ℝ) * (2*d) ≤ |detuning c| * (goal-b))
    (ht : 4 * |c| * u ≤ d) (pos : 0 < u^2 + a^2) (small : 104*(u^2 + a^2) ≤ d^4) :
    ∃ i, ∃ N : ℕ, d^4/(104*(u^2+a^2)) ≤ (N : ℝ) ∧
      d^2/4 ≤ ‖Successor.survivor (P i) (S i) (x i) N‖ ^ 2 ∧
      d^6/(416*(u^2+a^2)) ≤ duration (P i) (S i) (x i) N := by
  obtain ⟨i, hm⟩ := route K (fun i => S i (x i)) hit hk hh hs gap
  exact ⟨i, inverse_error (stroke i) (hp i) (hx i) (hu i) hk ha
    (hP i) (hJ i) (h i) hd hm ht pos small⟩

end Distinctions.Observer.RepairLaw
