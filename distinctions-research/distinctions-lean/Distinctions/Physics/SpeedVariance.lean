module

public import Distinctions.Physics.Recoil
public import Distinctions.Physics.CHSH
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-!
# Variance and rate of change for a binary test

The centered Robertson inequality follows from a positive quadratic
polynomial. We keep the commutator in real expectation form, exactly
as it appears when differentiating the Heisenberg observable.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def centered (ρ A : Op ι) : Op ι := A - mean ρ A • (1 : Op ι)

/-- The skew-adjoint generator in units where the time parameter is d/ℏ. -/
def skew (G : Op ι) : Op ι := (-Complex.I) • G

omit [DecidableEq ι] in
theorem skew_adjoint {G : Op ι} (hg : G.IsHermitian) : (skew G)ᴴ = -(skew G) := by
  simp [skew, hg.eq]

omit [DecidableEq ι] in
theorem skew_product (G : Op ι) : -(skew G) * skew G = G * G := by
  simp only [skew, neg_smul, neg_neg, mul_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.I_mul_I, neg_one_smul, one_smul]

theorem centered_hermitian {A : Op ι} (ha : A.IsHermitian) (ρ : Op ι) :
    (centered ρ A).IsHermitian := by
  simp [centered, IsHermitian, ha.eq]

theorem centered_square {ρ : Op ι} (hr : Density ρ) (A : Op ι) :
    mean ρ (centered ρ A * centered ρ A) = variance ρ A := by
  simp only [centered, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    mean_sub, mean_smul, hr.mean_one, variance]
  ring

theorem centered_commutator (ρ G A : Op ι) :
    centered ρ A * skew (centered ρ G) - skew (centered ρ G) * centered ρ A =
    A * skew G - skew G * A := by
  simp only [centered, skew, smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul]
  simp only [smul_comm (mean ρ A) (-Complex.I), smul_comm (mean ρ A) (mean ρ G)]
  abel

/-- A matrix version of the Robertson uncertainty inequality, valid for
mixed states. It includes the zero-variance case without division. -/
theorem robertson {ρ G A : Op ι} (hr : Density ρ) (hg : G.IsHermitian) (ha : A.IsHermitian) :
    mean ρ (A * skew G - skew G * A) ^ 2 ≤ 4 * variance ρ G * variance ρ A := by
  let X := skew (centered ρ G)
  let Y := centered ρ A
  have hx : Xᴴ = -X := skew_adjoint (centered_hermitian hg ρ)
  have hy : Yᴴ = Y := centered_hermitian ha ρ
  have hquad (t : ℝ) : 0 ≤ variance ρ G * (t * t) + mean ρ (A * skew G - skew G * A) * t +
      variance ρ A := by
    have h := hr.nonneg (posSemidef_conjTranspose_mul_self (t • X + Y))
    have hmul : (t • X + Y)ᴴ * (t • X + Y) =
        t • (t • (-X * X)) + t • (Y * X - X * Y) + Y * Y := by
      simp only [conjTranspose_add, conjTranspose_smul, star_trivial, hx, hy,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, neg_mul, smul_neg]
      abel
    rw [hmul, mean_add, mean_add, mean_smul, mean_smul, mean_smul] at h
    have hxx : mean ρ (-X * X) = variance ρ G :=
      (congrArg (mean ρ) (skew_product _)).trans (centered_square hr G)
    have hxy : Y * X - X * Y = A * skew G - skew G * A := centered_commutator ρ G A
    have hyy : mean ρ (Y * Y) = variance ρ A := centered_square hr A
    rw [hxx, hxy, hyy] at h
    linarith only [h]
  exact sub_nonpos.mp (discrim_le_zero hquad)

/-- The normalized binary readout cannot change at the maximal rate
near a deterministic outcome. -/
theorem binary_rate {ρ G A : Op ι} (hr : Density ρ) (hg : G.IsHermitian) (ha : Binary A) :
    mean ρ (A * skew G - skew G * A) ^ 2 ≤
      (2 * Real.sqrt (variance ρ G)) ^ 2 * (1 - mean ρ A ^ 2) := by
  have hv : 0 ≤ variance ρ G := sub_nonneg.mpr (mean_sq_le hr hg)
  rw [mul_pow, Real.sq_sqrt hv, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact (robertson hr hg ha.hermitian).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub (second_moment_le_one hr ha) le_rfl)
      (mul_nonneg (by norm_num) hv))

theorem binary_mean_abs {ρ A : Op ι} (hr : Density ρ) (ha : Binary A) :
    |mean ρ A| ≤ 1 := by
  have hp := hr.nonneg ha.plus
  have hm := hr.nonneg ha.minus
  rw [mean_add, hr.mean_one] at hp
  rw [mean_sub, hr.mean_one] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Distinctions.Physics
