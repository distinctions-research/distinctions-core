module

public import Distinctions.Memory.OrbitSplit

@[expose] public section

/-!
# Separating a point from a compact orbit by a moment

Normalize a squared polynomial so that it is at most one on the
unwanted compact set and strictly larger than one at a target point.
Some positive power then separates their averages. A continuous bump
below the high values avoids any asymptotic interchange of limits.
-/

noncomputable section
namespace Distinctions.Memory.Orbit
open MeasureTheory Set
variable {G : Type*} [TopologicalSpace G] [CompactSpace G]

theorem moment_gap [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {P Q : G → ℝ} (hp : Continuous P) (hq : Continuous Q)
    (h₁ : ∀ g, 0 ≤ P g) (h₂ : ∀ g, Q g ∈ Icc (0:ℝ) 1) {a : G} (ha : 1 < P a) :
    ∃ n : ℕ, (∫ g, Q g ^ n ∂μ) < ∫ g, P g ^ n ∂μ := by
  obtain ⟨r,hr,hr'⟩ := exists_between ha
  have hr₀ : 0 < r := zero_lt_one.trans hr
  let b (g : G) := min 1 (max 0 (P g - r))
  have hc : Continuous b := continuous_const.min (continuous_const.max (hp.sub continuous_const))
  have hb (g : G) : 0 ≤ b g := le_min zero_le_one (le_max_left _ _)
  have hba : 0 < b a := lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr hr'))
  have hi : Integrable b μ := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpos : 0 < ∫ g, b g ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hc hi hb hba.ne'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∫ _ : G, (1:ℝ) ∂μ) / (∫ g, b g ∂μ)) hr
  refine ⟨n,?_⟩
  calc
    (∫ g, Q g ^ n ∂μ) ≤ ∫ _ : G, (1:ℝ) ∂μ := by
      apply integral_mono ((hq.pow n).integrable_of_hasCompactSupport (.of_compactSpace _))
        (continuous_const.integrable_of_hasCompactSupport (.of_compactSpace _))
      exact fun g => pow_le_one₀ (h₂ g).1 (h₂ g).2
    _ < r^n * ∫ g, b g ∂μ := (div_lt_iff₀ hpos).mp hn
    _ = ∫ g, r^n * b g ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ g, P g ^ n ∂μ := by
      apply integral_mono (hi.const_mul _) ((hp.pow n).integrable_of_hasCompactSupport
        (.of_compactSpace _))
      intro g
      by_cases h : r ≤ P g
      · exact (mul_le_of_le_one_right (pow_nonneg hr₀.le n) (min_le_left _ _)).trans
          (pow_le_pow_left₀ hr₀.le h n)
      · have hzero : b g = 0 := by
          unfold b
          rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),min_eq_right zero_le_one]
        change r^n * b g ≤ P g ^ n
        rw [hzero,mul_zero]
        exact pow_nonneg (h₁ g) n

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single normalization works simultaneously for every group element. -/
theorem peak {D : G → E → ℝ} (hD : Split D) {x z : E} {a : G}
    (hx : ∀ g, 0 < D g x) (hz : D a z = 0) :
    ∃ P : G → E → ℝ, Split P ∧ (∀ g, 0 ≤ P g z) ∧ (∀ g, P g x ∈ Icc (0:ℝ) 1) ∧
      1 < P a z ∧ (∀ g g' y y', D g y = D g' y' → P g y = P g' y') := by
  have hu : (univ : Set G).Nonempty := ⟨a,mem_univ _⟩
  obtain ⟨i,_,hi⟩ := isCompact_univ.exists_isMinOn hu (hD.continuous x).continuousOn
  obtain ⟨j,_,hj⟩ := isCompact_univ.exists_isMaxOn hu (hD.continuous x).continuousOn
  let M := D j x + 1
  let d := M - D i x
  have h₁ (g : G) : D i x ≤ D g x := hi (mem_univ g)
  have h₂ (g : G) : D g x ≤ D j x := hj (mem_univ g)
  have hd : 0 < d := by unfold d M; linarith [h₁ j]
  refine ⟨fun g y => ((M - D g y) * d⁻¹)^2,
    (((Split.const _).sub hD).mul (Split.const _)).pow _, fun _ => sq_nonneg _, ?_, ?_, ?_⟩
  · intro g
    have hn : 0 ≤ M - D g x := by unfold M; linarith [h₂ g]
    have hl : M - D g x ≤ d := sub_le_sub_left (h₁ g) _
    exact ⟨sq_nonneg _, pow_le_one₀ (mul_nonneg hn (inv_nonneg.mpr hd.le))
      (by rw [← div_eq_mul_inv,div_le_one hd]; exact hl)⟩
  · dsimp only
    rw [hz,sub_zero,← div_eq_mul_inv]
    have h : 1 < M/d := (one_lt_div hd).mpr (sub_lt_self _ (hx i))
    nlinarith
  · intro g g' y y' h
    dsimp only
    rw [h]

end Distinctions.Memory.Orbit
