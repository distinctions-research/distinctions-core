module

public import Distinctions.Physics.SpeedAngle
public import Distinctions.Physics.SpeedVariance
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Finite-dimensional quantum speed limit for binary discrimination

The matrix exponential exp(−itG) gives the evolution. Its pullback
derivative is a commutator. The mixed-state Robertson
inequality and the scalar arcsine estimate control any binary test over
any time interval, with no invertibility assumption on the state.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- With t = d/ℏ, the unitary translating a reader by d. -/
def evolution (G : Op ι) (t : ℝ) : Op ι := NormedSpace.exp ℝ (t • skew G)

/-- Heisenberg evolution of an observable. -/
def evolveTest (G : Op ι) (t : ℝ) (A : Op ι) : Op ι :=
  (evolution G t)ᴴ * A * evolution G t

/-- Schrödinger evolution of a density matrix. -/
def evolveState (G : Op ι) (t : ℝ) (ρ : Op ι) : Op ι :=
  evolution G t * ρ * (evolution G t)ᴴ

theorem evolution_adjoint {G : Op ι} (hg : G.IsHermitian) (t : ℝ) :
    (evolution G t)ᴴ = NormedSpace.exp ℝ (t • (-skew G)) := by
  rw [evolution, ← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial, skew_adjoint hg]

theorem evolution_unitary {G : Op ι} (hg : G.IsHermitian) (t : ℝ) :
    (evolution G t)ᴴ * evolution G t = 1 := by
  rw [evolution_adjoint hg, evolution, smul_neg, ← Matrix.exp_add_of_commute,
    neg_add_cancel, NormedSpace.exp_zero]
  exact (Commute.refl _).neg_left

@[simp] theorem evolution_zero (G : Op ι) : evolution G 0 = 1 := by
  rw [evolution, zero_smul, NormedSpace.exp_zero]

@[simp] theorem evolveTest_zero (G A : Op ι) : evolveTest G 0 A = A := by
  simp only [evolveTest, evolution_zero, conjTranspose_one, one_mul, mul_one]

@[simp] theorem evolveState_zero (G ρ : Op ι) : evolveState G 0 ρ = ρ := by
  simp only [evolveState, evolution_zero, conjTranspose_one, one_mul, mul_one]

theorem evolveTest_binary {G A : Op ι} (hg : G.IsHermitian) (ha : Binary A) (t : ℝ) :
    Binary (evolveTest G t A) := by
  constructor
  · simpa only [evolveTest, mul_add, add_mul, mul_one, evolution_unitary hg] using
      ha.plus.conjTranspose_mul_mul_same (evolution G t)
  · simpa only [evolveTest, mul_sub, sub_mul, mul_one, evolution_unitary hg] using
      ha.minus.conjTranspose_mul_mul_same (evolution G t)

theorem evolveState_density {G ρ : Op ι} (hg : G.IsHermitian) (hr : Density ρ) (t : ℝ) :
    Density (evolveState G t ρ) := by
  refine ⟨hr.psd.mul_mul_conjTranspose_same _, ?_⟩
  rw [evolveState, trace_mul_cycle, evolution_unitary hg, one_mul, hr.normalized]

theorem evolveState_mean (G ρ A : Op ι) (t : ℝ) :
    mean (evolveState G t ρ) A = mean ρ (evolveTest G t A) := by
  rw [evolveState, evolveTest, mean, mean, Matrix.mul_assoc (evolution G t) ρ,
    Matrix.mul_assoc (evolution G t), trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

/- Differentiation is local to this lemma. The continuous linear
functional is X ↦ Re tr(ρX). -/
set_option maxHeartbeats 600000 in
theorem test_derivative {G : Op ι} (hg : G.IsHermitian) (ρ A : Op ι) (t : ℝ) :
    HasDerivAt (fun u => mean ρ (evolveTest G u A))
      (mean ρ (evolveTest G t A * skew G - skew G * evolveTest G t A)) t := by
  letI : NormedRing (Op ι) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Op ι) := Matrix.linftyOpNormedAlgebra
  let F : Op ι →ₗ[ℝ] ℝ := {
    toFun := mean ρ
    map_add' := mean_add ρ
    map_smul' := fun r M => mean_smul ρ M r }
  let L := LinearMap.toContinuousLinearMap F
  have hl : HasDerivAt (fun u : ℝ => (evolution G u)ᴴ)
      ((-skew G) * (evolution G t)ᴴ) t := by
    simp only [evolution_adjoint hg]
    exact hasDerivAt_exp_smul_const' _ _
  have hr : HasDerivAt (evolution G) (evolution G t * skew G) t :=
    hasDerivAt_exp_smul_const (skew G) t
  have h := (hl.mul_const A).mul hr
  have h' : HasDerivAt (fun u => evolveTest G u A)
      (evolveTest G t A * skew G - skew G * evolveTest G t A) t := by
    simpa only [evolveTest, Matrix.mul_assoc, neg_mul, sub_eq_add_neg, add_comm] using h
  exact L.hasFDerivAt.comp_hasDerivAt t h'

/-- An observable form of the Mandelstam–Tamm bound. The generator
variance is taken in the initial state. -/
theorem test_angle_bound {ρ G A : Op ι} (hr : Density ρ) (hg : G.IsHermitian)
    (ha : Binary A) (s t : ℝ) :
    |Real.arcsin (mean ρ (evolveTest G t A)) - Real.arcsin (mean ρ (evolveTest G s A))| ≤
      2 * Real.sqrt (variance ρ G) * |t - s| :=
  bounded_arcsin_path (by positivity) (test_derivative hg ρ A)
    (fun u => binary_mean_abs hr (evolveTest_binary hg ha u))
    (fun u => binary_rate hr hg (evolveTest_binary hg ha u)) s t

/-- Any single binary measurement distinguishing the two time-translated
states has bias angle bounded by elapsed time times standard deviation. -/
theorem quantum_speed_limit {ρ G A : Op ι} (hr : Density ρ) (hg : G.IsHermitian)
    (ha : Binary A) (s t : ℝ) :
    Real.arcsin (|mean (evolveState G s ρ) A - mean (evolveState G t ρ) A| / 2) ≤
      |t - s| * Real.sqrt (variance ρ G) := by
  rw [evolveState_mean, evolveState_mean]
  apply (bias_angle (binary_mean_abs hr (evolveTest_binary hg ha s))
    (binary_mean_abs hr (evolveTest_binary hg ha t))).trans
  rw [abs_sub_comm]
  linarith only [test_angle_bound hr hg ha s t]

end Distinctions.Physics
