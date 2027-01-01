module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Pulses in a complex operator algebra

The two spectral calculations needed for a three-carrier exchange can both
be made by multiplying on the right. No choice of eigenbasis is needed.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- Evolve by a fixed generator for a given signed angle. -/
def pulse (H : R) (t : ℝ) : R := NormedSpace.exp ℂ ((-t * I : ℂ) • H)

theorem pulse_zero (H : R) : pulse H 0 = 1 := by
  simp [pulse, NormedSpace.exp_zero]

theorem pulse_commute {H G : R} (h : Commute H G) (s t : ℝ) :
    Commute (pulse H s) (pulse G t) :=
  ((h.smul_left _).smul_right _).exp ℂ

variable [CompleteSpace R]

theorem pulse_add (H : R) (s t : ℝ) :
    pulse H (s + t) = pulse H s * pulse H t := by
  unfold pulse
  rw [ofReal_add, neg_add, add_mul, add_smul,
    NormedSpace.exp_add_of_commute ((Commute.refl H).smul_left _ |>.smul_right _)]

theorem pulse_undo (H : R) (t : ℝ) : pulse H (-t) * pulse H t = 1 := by
  rw [← pulse_add, neg_add_cancel, pulse_zero]

/-- A single eigenspace determines how the exponential acts on its columns. -/
theorem pulse_eigen {H V : R} {z : ℂ} (h : H * V = z • V) (t : ℝ) :
    pulse H t * V = Complex.exp (-t * I * z) • V := by
  set u := (-t * I : ℂ)
  have step (n : ℕ) : (u • H) ^ n * V = (u * z) ^ n • V := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, smul_mul_assoc, h, smul_smul, mul_smul_comm, ih,
        smul_smul, ← pow_succ']
  rw [Complex.exp_eq_exp_ℂ]
  have l := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (u • H)).mul_right V
  have r := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (u * z)).smul_const V
  simp only [smul_mul_assoc, step, smul_smul] at l
  simp only [smul_eq_mul] at r
  exact l.unique r

/-- A generator with square three times itself gives an exact period. -/
theorem central_period {K : R} (h : K * K = (3 : ℂ) • K) :
    pulse K (2 * π / 3) = 1 := by
  have a := pulse_eigen h (2 * π / 3)
  rw [show (-(↑(2 * π / 3 : ℝ) : ℂ) * I * 3) = -(2 * π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_smul] at a
  have b : K * ((3 : ℂ) • (1 : R) - K) = (0 : ℂ) • ((3 : ℂ) • (1 : R) - K) := by
    rw [mul_sub, mul_smul_comm, mul_one, h, sub_self, zero_smul]
  have c := pulse_eigen b (2 * π / 3)
  rw [mul_zero, Complex.exp_zero, one_smul, mul_sub, mul_smul_comm, mul_one, a] at c
  exact smul_right_injective R (by norm_num : (3 : ℂ) ≠ 0) (sub_left_inj.mp c)

/-- A quarter-turn about an involution is that involution up to phase. -/
theorem swap_pulse {A : R} (h : A * A = 1) : pulse A (π / 2) = (-I) • A := by
  have plus : A * (1 + A) = (1 : ℂ) • (1 + A) := by
    rw [mul_add, mul_one, h, one_smul, add_comm]
  have minus : A * (1 - A) = (-1 : ℂ) • (1 - A) := by
    rw [mul_sub, mul_one, h, neg_smul, one_smul, neg_sub]
  have p := pulse_eigen plus (π / 2)
  have m := pulse_eigen minus (π / 2)
  rw [mul_one, ofReal_div, ofReal_ofNat, ← neg_div, Complex.exp_neg_pi_div_two_mul_I,
    mul_add, mul_one] at p
  rw [mul_neg_one, ← neg_mul, neg_neg, ofReal_div, ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I, mul_sub, mul_one] at m
  calc
    pulse A (π / 2) = (1/2 : ℂ) • ((pulse A (π / 2) + pulse A (π / 2) * A) +
        (pulse A (π / 2) - pulse A (π / 2) * A)) := by module
    _ = _ := by rw [p, m]; module

end Distinctions.Observer.ReturnCarrier
