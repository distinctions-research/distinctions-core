module

public import Distinctions.Memory.FinitePulseBell
public import Distinctions.Memory.FinitePulseWords
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Whole-carrier hypotheses for the finite comparison

Sections 30–33 of What a Memory Must Do. Start with affine conditional
channels on the carrier ball, invariance of the terminal sharp test,
nonsignalling for ball inputs and the smooth slot experiments. The
tangent channel and its ordered expansion are consequences.
-/

noncomputable section
namespace Distinctions.Memory

open RealInnerProductSpace

variable {E G Y Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]
  [Fintype Ω] {v : E}

/-- An affine map of the ball preserving the terminal click statistic.
The condition is imposed only on physical inputs. -/
structure PoleMap (v : E) where
  linear : E →ₗ[ℝ] E
  offset : E
  ball : ∀ x, ‖x‖ ≤ 1 → ‖linear x + offset‖ ≤ 1
  terminal : ∀ x, ‖x‖ ≤ 1 → ⟪v,linear x + offset⟫ = ⟪v,x⟫

namespace PoleMap

variable (T : PoleMap v) (hv : ‖v‖ = 1)

def act (x : E) := T.linear x + T.offset

private theorem pole_unique {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) (he : ⟪x,y⟫ = 1) :
    y = x := by
  suffices h : ‖x - y‖ = 0 from (sub_eq_zero.mp (norm_eq_zero.mp h)).symm
  have hh := norm_sub_sq_real x y
  rw [hx, he] at hh
  nlinarith [norm_nonneg y]

include hv

theorem poles : T.act v = v ∧ T.act (-v) = -v := by
  have hm : ‖-v‖ = 1 := by rw [norm_neg, hv]
  constructor
  · apply pole_unique hv (T.ball v hv.le)
    rw [T.terminal v hv.le, real_inner_self_eq_norm_sq, hv, one_pow]
  · apply pole_unique hm (T.ball (-v) hm.le)
    rw [inner_neg_left, T.terminal (-v) hm.le, inner_neg_right, real_inner_self_eq_norm_sq,
      hv, one_pow, neg_neg]

theorem offset_zero : T.offset = 0 := by
  obtain ⟨hp, hm⟩ := T.poles hv
  simp only [act, map_neg] at hp hm
  have h : (2 : ℝ) • T.offset = 0 := by
    rw [two_smul]
    calc
      _ = (T.linear v + T.offset) + (-T.linear v + T.offset) := by abel
      _ = 0 := by rw [hp, hm, add_neg_cancel]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem act_eq (x : E) : T.act x = T.linear x := by rw [act, T.offset_zero hv, add_zero]

theorem fixed : T.linear v = v := (T.act_eq hv v).symm.trans (T.poles hv).1

theorem axial (x : E) : ⟪v,T.linear x⟫ = ⟪v,x⟫ := by
  by_cases hz : x = 0
  · simp [hz]
  have hnorm := norm_pos_iff.mpr hz
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have h := T.terminal _ hunit.le
  rw [T.offset_zero hv, add_zero, map_smul, real_inner_smul_right, real_inner_smul_right] at h
  exact mul_left_cancel₀ (inv_ne_zero hnorm.ne') h

theorem tangent_mem (x : E) (h : x ∈ Tangent v) : T.linear x ∈ Tangent v := by
  rw [Tangent, Submodule.mem_orthogonal_singleton_iff_inner_right, T.axial hv]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp h

def tangent : Tangent v →ₗ[ℝ] Tangent v := T.linear.restrict (T.tangent_mem hv)

theorem tangent_coe (w : Tangent v) : (T.tangent hv w : E) = T.linear w := rfl

theorem decompose (x : E) : T.act x = extendTangent hv (T.tangent hv) x := by
  rw [T.act_eq hv, extendTangent, T.tangent_coe]
  change T.linear x = ⟪v,x⟫ • v + T.linear (x - ⟪v,x⟫ • v)
  rw [map_sub, map_smul, T.fixed hv, add_sub_cancel]

theorem contraction (x : E) : ‖T.linear x‖ ≤ ‖x‖ := by
  by_cases hz : x = 0
  · simp [hz]
  have hnorm := norm_pos_iff.mpr hz
  have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
  have h := T.ball _ hunit.le
  rw [T.offset_zero hv, add_zero, map_smul, norm_smul_of_nonneg (inv_nonneg.mpr hnorm.le),
    inv_mul_le_iff₀ hnorm, mul_one] at h
  exact h

end PoleMap


/-- Conditional channels on an independently supplied carrier. At a
zero-weight outcome the channel can be chosen as identity. The smooth
word tests and the identity-frame condition concern positive weights. -/
structure BallExperiment (v : E) (G Y Ω : Type) [Group G] [Fintype Ω] where
  blank : ‖v‖ = 1
  weight : Y → Ω → ℝ
  nonnegative : ∀ y b, 0 ≤ weight y b
  normalized : ∀ y, ∑ b, weight y b = 1
  channel : Y → Ω → G → PoleMap v
  identity : ∀ y b, 0 < weight y b → ∀ x, (channel y b 1).act x = x
  nonsignalling : ∀ y z a x, ‖x‖ ≤ 1 →
    (∑ b, weight y b • (channel y b a).act x) = ∑ b, weight z b • (channel z b a).act x
  test : ∀ y b, 0 < weight y b → ∀ (n : ℕ) (g : Fin n → G) (w : Fin n → Tangent v),
    SecondVariation.Experiment (weight y b) (fun a => (channel y b a).tangent blank) g w

namespace BallExperiment

variable (P : BallExperiment v G Y Ω)

def response (y : Y) (b : Ω) (a : G) := (P.channel y b a).tangent P.blank

theorem word_law (y : Y) (b : Ω) (hp : 0 < P.weight y b) :
    WordLaw (P.weight y b) (P.response y b) := by
  apply SecondVariation.word_law hp _ (P.test y b hp)
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  exact ((P.channel y b 1).act_eq P.blank w).symm.trans (P.identity y b hp w)

theorem common (y z : Y) (a : G) (w : Tangent v) :
    ∑ b, P.weight y b • P.response y b a w =
    ∑ b, P.weight z b • P.response z b a w := by
  by_cases hz : w = 0
  · simp [hz]
  have hnorm := norm_pos_iff.mpr hz
  have hunit : ‖‖w‖⁻¹ • (w : E)‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hnorm.le), Submodule.norm_coe,
      inv_mul_cancel₀ hnorm.ne']
  have h := P.nonsignalling y z a _ hunit.le
  simp only [PoleMap.act_eq _ P.blank, map_smul,
    smul_comm (P.weight _ _) (‖w‖⁻¹), ← Finset.smul_sum] at h
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul, response, PoleMap.tangent_coe]
  exact smul_right_injective E (inv_ne_zero hnorm.ne') h

def carrier : Carrier G (Tangent v) Y Ω where
  p := P.weight
  D := P.response
  nonneg := P.nonnegative
  normalized := P.normalized
  average := P.common
  words := P.word_law

/-- The two conditional frame orientations after boundary removal. -/
def opposed (O : E ≃ₗᵢ[ℝ] E) (y : Y) (b : Ω) (g h : G) :=
  P.weight y b / 2 * (1 - ⟪v, O.symm ((P.channel y b (g⁻¹ * h)).act (O v))⟫)

/-- The measured four-way average. -/
def comparison (O : E ≃ₗᵢ[ℝ] E) (y : Y) (b : Ω) (g h : G) :=
  (P.opposed O y b g h + P.opposed O y b h g +
   P.opposed O.symm y b g h + P.opposed O.symm y b h g) / 4

theorem comparison_eq (O : E ≃ₗᵢ[ℝ] E) (y : Y) (b : Ω) (g h : G) :
    P.comparison O y b g h = P.carrier.distance P.blank O y b g h := by
  simp only [comparison, opposed, PoleMap.decompose _ P.blank]
  rfl

variable (O : E ≃ₗᵢ[ℝ] E) (hl : 0 < strength v O) (hu : strength v O < 1)

include hl hu

/-- A single pulse and its inverse produce positive kernels jointly
for all labels and settings, satisfying the exact comparison identity. -/
theorem comparison_kernels :
    ∃ K : Probe.ProbeKernels G Y Ω, ∀ y b g h,
      K.K y b g g = P.weight y b ∧
      (∀ a : G, K.K y b (a*g) (a*h) = K.K y b g h) ∧
      P.comparison O y b g h / (4 * strength v O * (1 - strength v O)) =
        (P.weight y b - K.K y b g h) / 2 := by
  have hp := direction_unit P.blank O hl hu
  have hm := inverse_direction_unit P.blank O hl hu
  refine ⟨P.carrier.kernels hp hm, fun y b g h => ⟨P.carrier.kernel_diagonal hp hm y b g,
    fun a => P.carrier.kernel_invariant _ _ _ _ a g h, ?_⟩⟩
  rw [P.comparison_eq]
  exact P.carrier.exact_strength P.blank O hl hu y b g h

theorem old_bell (Q : BallExperiment v G (Fin 2) Ω) (g : Fin 2 → G)
    (B : Fin 2 → Ω → ℝ) (hb : ∀ y, Probe.Signed (B y)) :
    let q := strength v O
    let C := fun x y => ∑ b, B y b * (Q.weight y b - 2 * (Q.comparison O y b 1 (g x) / (4 * q)))
    |Probe.bellScore C - 2 * q * ∑ b, B 0 b * Q.weight 0 b| ≤ 2 * Real.sqrt 2 * (1 - q) := by
  simp only [Q.comparison_eq]
  exact Q.carrier.finite_bell Q.blank O hl hu g B hb

end BallExperiment

end Distinctions.Memory
