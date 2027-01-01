module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What a Memory Must Do, §31. Reciprocity by loop reversal

The input is the ordered second variation of physical word probabilities.
Its off-diagonal terms only involve earlier/later pairs. No transpose
symmetry, matrix positivity or representation property is assumed.
The same law for length four gives the two loop orientations.
-/

noncomputable section
namespace Distinctions.Memory

open Filter Topology RealInnerProductSpace

variable {G W : Type} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {D : G → W →ₗ[ℝ] W} {p : ℝ} {n : ℕ}

/-- Each off-diagonal pair is taken in chronological order. The tangent vector wᵢ
includes the direction and signed speed of slot i. -/
def ordered (D : G → W →ₗ[ℝ] W) (g : Fin n → G) (w : Fin n → W) :=
  ∑ i, ∑ j, if i < j then 2 * ⟪w i, D ((g i)⁻¹ * g j) (w j)⟫
    else if i = j then ‖w i‖ ^ 2 else 0

/-- The order-two word expansion with a nonnegative click probability.
Only the right-hand limit is needed, since velocities can be negative. -/
structure WordLaw (p : ℝ) (D : G → W →ₗ[ℝ] W) : Prop where
  weight : 0 < p
  unit : D 1 = LinearMap.id
  expansion : ∀ (n : ℕ) (g : Fin n → G) (w : Fin n → W),
    ∃ click : ℝ → ℝ, (∀ t, 0 ≤ click t) ∧
      Tendsto (fun t => click t / t ^ 2) (𝓝[>] 0) (𝓝 (p / 4 * ordered D g w))

namespace WordLaw

variable (L : WordLaw p D)

include L

theorem ordered_nonneg (g : Fin n → G) (w : Fin n → W) : 0 ≤ ordered D g w := by
  obtain ⟨click, hn, ht⟩ := L.expansion n g w
  have hp := L.weight
  exact nonneg_of_mul_nonneg_right (ge_of_tendsto ht
    (Eventually.of_forall fun t => div_nonneg (hn t) (sq_nonneg t))) (by positivity)

/-- The commutator word uses velocities u,v,−u,−v. -/
theorem loop (g h : G) (u v : W) :
    ordered D ![g,h,g,h] ![u,v,-u,-v] =
      2 * (⟪u, D (g⁻¹ * h) v⟫ - ⟪v, D (h⁻¹ * g) u⟫) := by
  norm_num [ordered, Fin.sum_univ_succ, L.unit, inner_neg_left, inner_neg_right,
    real_inner_self_eq_norm_sq]
  simp +decide
  ring

/-- The inequality for either orientation forces equality. -/
theorem reciprocal (g h : G) (u v : W) :
    ⟪u, D (g⁻¹ * h) v⟫ = ⟪v, D (h⁻¹ * g) u⟫ := by
  have h₁ := L.ordered_nonneg ![g,h,g,h] ![u,v,-u,-v]
  have h₂ := L.ordered_nonneg ![h,g,h,g] ![v,u,-v,-u]
  rw [L.loop] at h₁ h₂
  linarith only [h₁,h₂]

/-- In finite dimension the reversed response is the transpose. -/
theorem adjoint [FiniteDimensional ℝ W] (g : G) : D g⁻¹ = LinearMap.adjoint (D g) := by
  ext u
  apply ext_inner_left ℝ
  intro v
  rw [LinearMap.adjoint_inner_right, real_inner_comm _ (D g v)]
  simpa using L.reciprocal g 1 v u

theorem ordered_eq (g : Fin n → G) (w : Fin n → W) :
    ordered D g w = ∑ i, ∑ j, ⟪w i, D ((g i)⁻¹ * g j) (w j)⟫ := by
  let F (i j : Fin n) := if i < j then 2 * ⟪w i, D ((g i)⁻¹ * g j) (w j)⟫
    else if i = j then ‖w i‖ ^ 2 else 0
  have hf : ordered D g w + ordered D g w =
      ∑ i, ∑ j, (F i j + F j i) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => F j i)]
    rfl
  have he (i j : Fin n) : F i j + F j i =
      2 * ⟪w i, D ((g i)⁻¹ * g j) (w j)⟫ := by
    rcases lt_trichotomy i j with h|h|h
    · simp [F, h, h.asymm, h.ne']
    · subst j
      simp [F, L.unit, real_inner_self_eq_norm_sq, two_mul]
    · simp [F, h, h.asymm, h.ne', L.reciprocal (g j) (g i) (w j) (w i)]
  simp only [he, ← Finset.mul_sum] at hf
  linarith only [hf]

/-- Positivity for every finite list, with arbitrary repeated frames. -/
theorem positive (g : Fin n → G) (w : Fin n → W) :
    0 ≤ ∑ i, ∑ j, ⟪w i, D ((g i)⁻¹ * g j) (w j)⟫ := by
  rw [← L.ordered_eq]
  exact L.ordered_nonneg g w

theorem contractive (g : G) (w : W) : ‖D g w‖ ≤ ‖w‖ := by
  have h := L.ordered_nonneg ![1,g] ![-D g w,w]
  norm_num [ordered, Fin.sum_univ_two, inner_neg_left, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg w]

end WordLaw
end Distinctions.Memory
