module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Timing forecasts from a saturated contrast

On a pair of installations, compare a normal unit contrast to a late unit
job. Split each output into the normal move slots and everything else.
The input overlap factors as program overlap times a hardware mismatch.
We take this factorization as the interface to the installation model.
No successful outcome on the late job is required.

The quantitative inequality keeps both complementary probabilities.
For exact service, every distinguishable timing pair forces orthogonal
programs. Applied at first disagreements this counts initial dimensions.
-/

namespace Distinctions.Observer.Forecast

open scoped InnerProductSpace

variable {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Two unit outputs compared on the same orthogonal split. The mismatch
is an absolute overlap factor, which may be arbitrarily small. -/
structure Comparison (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (a b : H) [InnerProductSpace 𝕜 H] where
  move : E
  rest : E
  wrong : E
  other : E
  D : ℝ
  normal : ‖move‖ ^ 2 + ‖rest‖ ^ 2 = 1
  late : ‖wrong‖ ^ 2 + ‖other‖ ^ 2 = 1
  overlap : ‖⟪a,b⟫_𝕜‖ * D = ‖⟪move,wrong⟫_𝕜 + ⟪rest,other⟫_𝕜‖

variable {a b : H} (W : Comparison 𝕜 E a b)

theorem split_bound :
    ‖⟪a,b⟫_𝕜‖ * W.D ≤ ‖W.move‖ * ‖W.wrong‖ + ‖W.rest‖ * ‖W.other‖ := by
  rw [W.overlap]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

/-- Sharp binary overlap bound in terms of the actual normal residual
probability r and actual late error e, before any relaxation to budgets. -/
theorem binary_bound {r e : ℝ} (hr : ‖W.rest‖ ^ 2 = r) (he : ‖W.wrong‖ ^ 2 = e) :
    ‖⟪a,b⟫_𝕜‖ * W.D ≤ √(1-r) * √e + √r * √(1-e) := by
  have hm : 1 - r = ‖W.move‖ ^ 2 := by linarith [W.normal]
  have ho : 1 - e = ‖W.other‖ ^ 2 := by linarith [W.late]
  rw [hm, ho, ← hr, ← he]
  simp only [Real.sqrt_sq (norm_nonneg _)]
  exact split_bound W

/-- A looser monotone bound remains valid when only upper bounds on
the two error probabilities are available. -/
theorem budgets {r e : ℝ} (hr : ‖W.rest‖ ^ 2 ≤ r) (he : ‖W.wrong‖ ^ 2 ≤ e) :
    ‖⟪a,b⟫_𝕜‖ * W.D ≤ √e + √r := by
  have hm : ‖W.move‖ ≤ 1 := by nlinarith [W.normal, sq_nonneg ‖W.rest‖]
  have ho : ‖W.other‖ ≤ 1 := by nlinarith [W.late, sq_nonneg ‖W.wrong‖]
  refine (split_bound W).trans (add_le_add ?_ ?_)
  · exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (Real.le_sqrt_of_sq_le he)
  · exact (mul_le_of_le_one_right (norm_nonneg _) ho).trans (Real.le_sqrt_of_sq_le hr)

/-- Late success is irrelevant. Saturation on the normal contrast
and zero wrong probability suffice for an exact separation. -/
theorem separate (hd : 0 < W.D) (hm : ‖W.move‖ ^ 2 = 1) (he : W.wrong = 0) :
    ⟪a,b⟫_𝕜 = 0 := by
  have hr : ‖W.rest‖ = 0 := sq_eq_zero_iff.mp (by linarith [W.normal])
  have hz := split_bound W
  rw [he, norm_zero, hr, mul_zero, zero_mul, add_zero] at hz
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left hz hd) (norm_nonneg _))

/-- Pairwise witnesses may be different experiments. Each compares the
same two initial programs associated with its pair of schedules. -/
theorem forecast_width {I : Type*} [Fintype I] [FiniteDimensional 𝕜 H]
    (program : I → H) (unit : ∀ i, ‖program i‖ = 1)
    (tests : ∀ i j, i ≠ j → ∃ w : Comparison 𝕜 E (program i) (program j),
      0 < w.D ∧ ‖w.move‖ ^ 2 = 1 ∧ w.wrong = 0) :
    Fintype.card I ≤ Module.finrank 𝕜 H := by
  have ho : Orthonormal 𝕜 program := by
    refine ⟨unit, ?_⟩
    intro i j hij
    obtain ⟨w, hd, hm, he⟩ := tests i j hij
    exact separate w hd hm he
  exact ho.linearIndependent.fintype_card_le_finrank

/-- All binary schedules require exponential width if the first
disagreement of each pair supplies a witness on the initial programs. -/
theorem binary_schedules {N : ℕ} [FiniteDimensional 𝕜 H]
    (program : (Fin N → Bool) → H) (unit : ∀ i, ‖program i‖ = 1)
    (tests : ∀ i j, i ≠ j → ∃ w : Comparison 𝕜 E (program i) (program j),
      0 < w.D ∧ ‖w.move‖ ^ 2 = 1 ∧ w.wrong = 0) :
    2 ^ N ≤ Module.finrank 𝕜 H := by
  simpa [Fintype.card_fun] using forecast_width program unit tests

end Distinctions.Observer.Forecast
