module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two-sided affine velocities on a ball

A separate curve through each boundary point suffices. There is no
assumption of a common flow, a linear curve family or finite dimension.
-/
noncomputable section
namespace Distinctions.Memory.Dimension
open scoped RealInnerProductSpace
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Antipodes remove the translation, and polarization gives skewness. -/
theorem affine_tangent_skew {A : E →ₗ[ℝ] E} {b : E}
    (h : ∀ x : E, ‖x‖ = 1 → ⟪x, A x + b⟫ = 0) :
    b = 0 ∧ ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫ := by
  have unit (x : E) (hx : ‖x‖ = 1) : ⟪x,b⟫ = 0 ∧ ⟪x,A x⟫ = 0 := by
    have hp := h x hx
    have hn := h (-x) (by rwa [norm_neg])
    rw [inner_add_right] at hp
    rw [map_neg, inner_neg_left, inner_add_right, inner_neg_right] at hn
    constructor <;> linarith
  have all (x : E) : ⟪x,b⟫ = 0 ∧ ⟪x,A x⟫ = 0 := by
    by_cases hx : x = 0
    · simp [hx]
    have hn := norm_ne_zero_iff.mpr hx
    have hi := inv_ne_zero hn
    obtain ⟨hb,ha⟩ := unit (‖x‖⁻¹ • x) (by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hn])
    rw [real_inner_smul_left] at hb
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at ha
    exact ⟨(mul_eq_zero.mp hb).resolve_left hi,
      (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hi)).resolve_left hi⟩
  refine ⟨inner_self_eq_zero.mp (all b).1, ?_⟩
  intro x y
  have hxy := (all (x+y)).2
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, (all x).2, (all y).2,
    real_inner_comm (A x) y] at hxy
  linarith

/-- A two-sided derivative of physical marginal states has no translation
and has a skew linear part in the recovered ball coordinates. -/
theorem marginal_tangent {A : E →ₗ[ℝ] E} {b : E}
    (h : ∀ x : E, ‖x‖ = 1 → ∃ c : ℝ → E, c 0 = x ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ‖c t‖ ≤ 1) ∧ HasDerivAt c (A x + b) 0) :
    b = 0 ∧ ∀ x y : E, ⟪A x, y⟫ = -⟪x, A y⟫ := by
  apply affine_tangent_skew
  intro x hx
  obtain ⟨c,h₀,hb,hd⟩ := h x hx
  have hm : IsLocalMax (fun t => ‖c t‖ ^ 2) 0 := by
    filter_upwards [hb] with t ht
    rw [h₀, hx]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _
  have hz := hm.hasDerivAt_eq_zero hd.norm_sq
  rw [h₀] at hz
  linarith

end Distinctions.Memory.Dimension

