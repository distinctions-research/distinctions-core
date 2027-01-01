module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp moving score for three weights

A contrast test gives a lower bound on the three-weight diagonal form on
the plane of vectors summing to zero. We compute the exact loss allowed by
that test, including unused weight. Completing a chosen pair to a triple
of total one then reduces the score bound to a cubic identity.

These are scalar sector calculations. No simultaneous diagonalization or
physical realizability of a contrast test is inferred here.
-/

namespace Distinctions.Observer.RawScore

noncomputable section

/-- Distance from the equal-weight line in the normalization of the
three-weight contrast test. -/
def dispersion (x y z : ℝ) : ℝ :=
  Real.sqrt ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x))

/-- Pair score after assigning all remaining mass to the third entry. -/
def score (x y : ℝ) : ℝ := 2 * x * y * (1 - x - y)

/-- Sharp lower envelope in the three-weight regime. -/
def margin (δ : ℝ) : ℝ := 2 * (1 + δ) ^ 2 * (1 - 2 * δ) / 27

def cutoff : ℝ := (3 * Real.sqrt 5 - 5) / 8

variable {x y z δ : ℝ}

theorem dispersion_nonneg (x y z : ℝ) : 0 ≤ dispersion x y z :=
  Real.sqrt_nonneg _

theorem dispersion_sq (x y z : ℝ) :
    dispersion x y z ^ 2 = (x + y + z) ^ 2 - 3 * (x * y + y * z + z * x) := by
  apply Real.sq_sqrt
  nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

theorem coordinate_bound (x y z : ℝ) : |2 * z - x - y| ≤ 2 * dispersion x y z := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (dispersion_nonneg x y z))).mp
  rw [sq_abs]
  nlinarith only [dispersion_sq x y z, sq_nonneg (x - y)]

theorem add_third (x y z : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    dispersion x y (z + u) ≤ dispersion x y z + u := by
  apply (sq_le_sq₀ (dispersion_nonneg ..) (add_nonneg (dispersion_nonneg ..) hu)).mp
  have h := mul_le_mul_of_nonneg_right (abs_le.mp (coordinate_bound x y z)).2 hu
  nlinarith only [dispersion_sq x y z, dispersion_sq x y (z + u), h]

/-- Completing the third weight spends at most the unused mass. -/
theorem completion (hs : x + y + z ≤ 1)
    (hl : 1 - (x + y + z) + dispersion x y z ≤ δ) :
    dispersion x y (1 - x - y) ≤ δ := by
  have h := add_third x y z (sub_nonneg.mpr hs)
  rw [show z + (1 - (x + y + z)) = 1 - x - y by ring] at h
  linarith only [hl, h]

/-- The cubic excess at the actual dispersion factors into a square
and one nonnegative coordinate bound. -/
theorem excess (hs : x + y + z = 1) :
    2 * x * y * z - margin (dispersion x y z) =
      2 / 27 * (3 * z - 1 - dispersion x y z) ^ 2 *
        (3 * z - 1 + 2 * dispersion x y z) := by
  have hd := dispersion_sq x y z
  rw [hs] at hd
  have he : y = 1 - x - z := by linarith only [hs]
  unfold margin
  rw [he] at hd ⊢
  nlinarith only [congrArg (fun t : ℝ => t * z) hd]

/-- Strict decrease makes any slack in the dispersion bound detectable. -/
theorem margin_strict {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    margin s < margin r := by
  have hs := hr.trans_lt hrs
  have hp : 0 < 3 * (s + r) + 2 * (s ^ 2 + s * r + r ^ 2) := by
    nlinarith only [hr, hs, mul_nonneg hs.le hr, sq_nonneg r, sq_nonneg s]
  unfold margin
  nlinarith only [mul_pos (sub_pos.mpr hrs) hp]

theorem margin_anti {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    margin s ≤ margin r := by
  rcases hrs.eq_or_lt with he | hl
  · exact le_of_eq (congrArg margin he.symm)
  · exact (margin_strict hr hl).le

theorem score_of_dispersion (hs : x + y + z = 1) (hd : dispersion x y z ≤ δ) :
    margin δ ≤ 2 * x * y * z := by
  apply (margin_anti (dispersion_nonneg ..) hd).trans
  rw [← sub_nonneg, excess hs]
  have h : 0 ≤ 3 * z - 1 + 2 * dispersion x y z := by
    linarith only [hs, (abs_le.mp (coordinate_bound x y z)).1]
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h

theorem product_lower (hδ : 0 ≤ δ) (hs : x + y + z = 1)
    (hd : 1 - 3 * (x * y + y * z + z * x) ≤ δ ^ 2) :
    (1 + δ) ^ 2 * (1 - 2 * δ) / 27 ≤ x * y * z := by
  have hb : dispersion x y z ≤ δ := by
    apply (sq_le_sq₀ (dispersion_nonneg ..) hδ).mp
    simpa [dispersion_sq, hs] using hd
  have h := score_of_dispersion hs hb
  unfold margin at h
  linarith only [h]

theorem score_lower (hs : x + y + z ≤ 1)
    (hl : 1 - (x + y + z) + dispersion x y z ≤ δ) :
    margin δ ≤ score x y :=
  score_of_dispersion (by ring) (completion hs hl)

/-- The critical tolerance lies strictly inside the three-weight regime. -/
theorem cutoff_range : 0 < cutoff ∧ cutoff < 1 / 4 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold cutoff
  constructor <;> nlinarith [Real.sqrt_nonneg (5 : ℝ)]

theorem margin_cutoff : margin cutoff = 1 / 16 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h₃ : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h]
  unfold margin cutoff
  nlinarith only [h, h₃]

theorem margin_gt_iff (hδ : 0 ≤ δ) :
    1 / 16 < margin δ ↔ δ < cutoff := by
  rw [← margin_cutoff]
  constructor
  · intro h
    exact lt_of_not_ge fun hge => (not_le.mpr h) (margin_anti cutoff_range.1.le hge)
  · exact margin_strict hδ

/-- The scalar extremizer is strictly positive throughout the applicable
three-weight regime. -/
theorem attaining (hδ : 0 ≤ δ) (hu : δ < 1 / 2) :
    let a := (1 + δ) / 3
    let b := (1 - 2 * δ) / 3
    0 < a ∧ 0 < b ∧ a + a + b = 1 ∧ dispersion a a b = δ ∧ score a a = margin δ := by
  dsimp only
  refine ⟨by linarith, by linarith, by ring, ?_, ?_⟩
  · apply (sq_eq_sq₀ (dispersion_nonneg ..) hδ).mp
    rw [dispersion_sq]
    ring
  · unfold score margin
    ring

/-- Exact threshold for a universal strict guarantee on positive scalar
triples, including those with unused mass. The cutoff triple itself
refutes every larger tolerance. -/
theorem guarantee_iff (hδ : 0 ≤ δ) :
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z ≤ 1 →
      1 - (x + y + z) + dispersion x y z ≤ δ → 1 / 16 < score x y) ↔
    δ < cutoff := by
  constructor
  · intro h
    by_contra! hge
    obtain ⟨ha, hb, hs, hd, he⟩ := attaining cutoff_range.1.le (by linarith [cutoff_range.2])
    have hl := h _ _ _ ha ha hb hs.le (by rw [hs, hd]; linarith)
    rw [he, margin_cutoff] at hl
    exact lt_irrefl _ hl
  · intro hd _ _ _ _ _ _ hs hl
    exact lt_of_lt_of_le ((margin_gt_iff hδ).mpr hd) (score_lower hs hl)

/-- The two-variable criterion is proved also for a vanishing leading
coefficient, where completing the square by division would fail. -/
theorem quadratic_iff (A B C : ℝ) :
    (∀ u v : ℝ, 0 ≤ A * u ^ 2 + 2 * B * u * v + C * v ^ 2) ↔
      0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ A * C := by
  constructor
  · intro h
    have ha : 0 ≤ A := by simpa using h 1 0
    have hc : 0 ≤ C := by simpa using h 0 1
    refine ⟨ha, hc, ?_⟩
    rcases ha.eq_or_lt with he | hp
    · subst A
      nlinarith only [h (-(C + 1)) (2 * B)]
    · by_contra! hn
      nlinarith only [h (-B) A, mul_pos hp (sub_pos.mpr hn)]
  · rintro ⟨ha, hc, hd⟩ u v
    rcases ha.eq_or_lt with he | hp
    · subst A
      have hb : B = 0 := by nlinarith only [hd]
      simpa [hb] using mul_nonneg hc (sq_nonneg v)
    · by_contra! hn
      nlinarith only [mul_neg_of_pos_of_neg hp hn, sq_nonneg (A * u + B * v),
        mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg v)]

/-- The three entries of a contrast are `u`, `v`, and `-u-v`. -/
def Contrast (x y z δ : ℝ) : Prop :=
  ∀ u v : ℝ, (1 - δ) * (u ^ 2 + v ^ 2 + (u + v) ^ 2) ≤
    3 * (x * u ^ 2 + y * v ^ 2 + z * (u + v) ^ 2)

/-- The scalar dispersion condition is necessary and sufficient for
the full plane test. Testing only the three pair directions gives the
trace bound but need not attain the least direction. -/
theorem contrast_iff :
    Contrast x y z δ ↔ 1 - (x + y + z) + dispersion x y z ≤ δ := by
  let A := 3 * (x + z) - 2 * (1 - δ)
  let B := 3 * z - (1 - δ)
  let C := 3 * (y + z) - 2 * (1 - δ)
  have he : Contrast x y z δ ↔ 0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ A * C := by
    rw [← quadratic_iff]
    unfold Contrast
    apply forall_congr'
    intro u
    apply forall_congr'
    intro v
    dsimp [A, B, C]
    constructor <;> intro h <;> linarith only [h]
  have det : A * C - B ^ 2 =
      3 * ((x + y + z - (1 - δ)) ^ 2 - dispersion x y z ^ 2) := by
    rw [dispersion_sq]
    dsimp [A, B, C]
    ring
  constructor
  · intro ht
    have hl : 0 ≤ x + y + z - (1 - δ) := by
      linarith only [ht 1 0, ht 0 1, ht 1 (-1)]
    have hd := (he.mp ht).2.2
    have hb : dispersion x y z ≤ x + y + z - (1 - δ) := by
      apply (sq_le_sq₀ (dispersion_nonneg ..) hl).mp
      linarith only [det, hd]
    linarith only [hb]
  · intro ht
    have hb : dispersion x y z ≤ x + y + z - (1 - δ) := by linarith only [ht]
    have hd := pow_le_pow_left₀ (dispersion_nonneg ..) hb 2
    have hy := (abs_le.mp (coordinate_bound x z y)).2
    have hx := (abs_le.mp (coordinate_bound y z x)).2
    rw [show dispersion x z y = dispersion x y z by unfold dispersion; congr 1; ring] at hy
    rw [show dispersion y z x = dispersion x y z by unfold dispersion; congr 1; ring] at hx
    apply he.mpr
    refine ⟨?_, ?_, ?_⟩
    · dsimp [A]
      linarith only [hb, hy]
    · dsimp [C]
      linarith only [hb, hx]
    · linarith only [det, hd]

/-- The exact margin already follows from contrasts and a mass budget. -/
theorem score_of_contrast (hs : x + y + z ≤ 1) (ht : Contrast x y z δ) :
    margin δ ≤ score x y :=
  score_lower hs (contrast_iff.mp ht)

/-- Conversely, the explicit weights attain the bound while passing
every contrast at the specified tolerance. -/
theorem sharp (hδ : 0 ≤ δ) (hu : δ < 1 / 2) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧
      Contrast x y z δ ∧ score x y = margin δ := by
  obtain ⟨ha, hb, hs, hd, he⟩ := attaining hδ hu
  refine ⟨_, _, _, ha, ha, hb, hs, contrast_iff.mpr ?_, he⟩
  rw [hs, hd, sub_self, zero_add]

theorem contrast_guarantee_iff (hδ : 0 ≤ δ) :
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z ≤ 1 →
      Contrast x y z δ → 1 / 16 < score x y) ↔ δ < cutoff := by
  simp only [contrast_iff]
  exact guarantee_iff hδ

/-- A finite mixture of scalar sectors preserves the same sharp margin.
The input is a family of sector tests and their accounting probabilities. -/
theorem averaged_score {ι : Type*} (s : Finset ι) (w x y z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (htotal : ∑ i ∈ s, w i = 1)
    (hs : ∀ i ∈ s, x i + y i + z i ≤ 1)
    (ht : ∀ i ∈ s, Contrast (x i) (y i) (z i) δ) :
    margin δ ≤ ∑ i ∈ s, w i * score (x i) (y i) := by
  calc
    margin δ = (∑ i ∈ s, w i) * margin δ := by rw [htotal, one_mul]
    _ = ∑ i ∈ s, w i * margin δ := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (score_of_contrast (hs i hi) (ht i hi)) (hw i hi)

/-- At equality the completed triple saturates the dispersion test,
and its third weight takes one of the two extremal values. -/
theorem score_eq_iff (hs : x + y + z = 1) (hd : dispersion x y z ≤ δ) :
    score x y = margin δ ↔ dispersion x y z = δ ∧
      (z = (1 + δ) / 3 ∨ z = (1 - 2 * δ) / 3) := by
  have he : score x y = 2 * x * y * z := by
    unfold score
    rw [show 1 - x - y = z by linarith only [hs]]
  rw [he]
  rcases hd.eq_or_lt with h | h
  · subst δ
    rw [and_iff_right rfl, ← sub_eq_zero, excess hs]
    simp only [mul_eq_zero, sq_eq_zero_iff]
    constructor
    · rintro ((hn | heq) | heq)
      · norm_num at hn
      · left; linarith only [heq]
      · right; linarith only [heq]
    · rintro (heq | heq)
      · left; right; linarith only [heq]
      · right; linarith only [heq]
  · have hl := lt_of_lt_of_le (margin_strict (dispersion_nonneg ..) h)
      (score_of_dispersion hs le_rfl)
    simp [h.ne, hl.ne']

/-- A tolerance below the cutoff where the three pair tests alone
would give a false strict guarantee. -/
theorem pair_tests_insufficient :
    let x : ℝ := 7 / 15
    let z : ℝ := 1 / 15
    let δ : ℝ := 1 / 5
    0 < z ∧ z < x ∧ x + x + z = 1 ∧
    1 - δ ≤ 3 / 2 * (x + x) ∧ 1 - δ ≤ 3 / 2 * (x + z) ∧
    δ < cutoff ∧ score x x < 1 / 16 ∧ ¬ Contrast x x z δ := by
  dsimp only
  have hc : (1 : ℝ) / 5 < cutoff :=
    (margin_gt_iff (by norm_num : (0 : ℝ) ≤ 1 / 5)).mp (by norm_num [margin])
  norm_num [score, hc]
  intro h
  norm_num at h
  have ht := h 1 1
  norm_num at ht

/-- Real quadratic form of the shortened three-job Gram. The three
summands come from hits, even misses, and unused common weight. -/
def gram (x y z a b c : ℝ) : ℝ :=
  x * a ^ 2 + y * b ^ 2 + z * c ^ 2 +
  (x * (b + c) ^ 2 + y * (a + c) ^ 2 + z * (a + b) ^ 2) / 2 +
  (1 - (x + y + z)) * (a + b + c) ^ 2

def GramTest (x y z δ : ℝ) : Prop :=
  ∀ a b c : ℝ, (1 - δ) / 2 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ gram x y z a b c

/-- The common direction has eigenvalue `3 - 2 * (x + y + z)`, which
already passes the test. Subtracting the mean reduces the rest exactly
to the contrast plane. -/
theorem gram_iff_contrast (hs : x + y + z ≤ 1) (hδ : 0 ≤ δ) :
    GramTest x y z δ ↔ Contrast x y z δ := by
  constructor
  · intro h u v
    have ht := h u v (-u - v)
    unfold gram at ht
    linarith only [ht]
  · intro h a b c
    let m := (a + b + c) / 3
    have ht := h (a - m) (b - m)
    have hp : 0 ≤ 3 - 2 * (x + y + z) - (1 - δ) / 2 := by linarith only [hs, hδ]
    have hm := mul_nonneg hp (sq_nonneg m)
    dsimp [m] at ht hm
    unfold gram
    linarith only [ht, hm]

theorem gram_iff (hs : x + y + z ≤ 1) (hδ : 0 ≤ δ) :
    GramTest x y z δ ↔ 1 - (x + y + z) + dispersion x y z ≤ δ :=
  (gram_iff_contrast hs hδ).trans contrast_iff

/-- The sharp threshold stated directly for all real directions of the
shortened Gram. -/
theorem gram_guarantee_iff (hδ : 0 ≤ δ) :
    (∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x + y + z ≤ 1 →
      GramTest x y z δ → 1 / 16 < score x y) ↔ δ < cutoff := by
  rw [← contrast_guarantee_iff hδ]
  constructor
  · intro h x y z hx hy hz hs ht
    exact h x y z hx hy hz hs ((gram_iff_contrast hs hδ).mpr ht)
  · intro h x y z hx hy hz hs ht
    exact h x y z hx hy hz hs ((gram_iff_contrast hs hδ).mp ht)

end

end Distinctions.Observer.RawScore
