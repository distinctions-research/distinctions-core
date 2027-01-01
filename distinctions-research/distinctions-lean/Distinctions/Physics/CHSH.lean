module

public import Distinctions.Physics.Tensor
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! # The finite CHSH operator
The Physics of a Record, §11. We prove the commutator identity for
reflections. A separate sum-of-squares proof of Tsirelson's bound applies
directly to *all* binary tests and mixed states.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {ι κ : Type}

/-- The CHSH operator with negative sign on the (1, 1) setting. -/
def bell (A A' : Op ι) (B B' : Op κ) : Op (ι × κ) :=
  A ⊗ₖ B + A ⊗ₖ B' + (A' ⊗ₖ B - A' ⊗ₖ B')

variable [Fintype ι] [DecidableEq ι]

/-- Even for nonprojective binary tests the second moment is at most one.
Add the two positive congruences (I ∓ A)(I ± A)(I ∓ A). -/
theorem second_moment_le_one {ρ A : Op ι} (hρ : Density ρ) (ha : Binary A) :
    mean ρ (A * A) ≤ 1 := by
  have hm := hρ.nonneg (ha.plus.conjTranspose_mul_mul_same (1 - A))
  have hp := hρ.nonneg (ha.minus.conjTranspose_mul_mul_same (1 + A))
  rw [ha.minus.isHermitian.eq] at hm
  rw [ha.plus.isHermitian.eq] at hp
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    mean_add, mean_sub, hρ.mean_one] at hm hp
  linarith

theorem quadratic_bound {ρ R T : Op ι} (hρ : Density ρ) (hr : R.IsHermitian)
    (ht : Binary T) (hc : R * T = T * R) (t : ℝ) :
    2 * t * mean ρ (T * R) ≤ mean ρ (R * R) + t ^ 2 := by
  have hherm : (t • T).IsHermitian := by simp [IsHermitian, ht.hermitian.eq]
  have h := hρ.square_nonneg (hr.sub hherm)
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
    mean_sub, mean_smul, hc] at h
  nlinarith [mul_le_mul_of_nonneg_left (second_moment_le_one hρ ht) (sq_nonneg t)]

variable [Fintype κ] [DecidableEq κ]

theorem bell_square {A A' : Op ι} {B B' : Op κ}
    (ha : Reflection A) (ha' : Reflection A') (hb : Reflection B) (hb' : Reflection B') :
    bell A A' B B' ^ 2 =
      4 - (A * A' - A' * A) ⊗ₖ (B * B' - B' * B) := by
  simp only [bell, pow_two, add_mul, sub_mul, mul_add, mul_sub, ← mul_kronecker_mul,
    ha.sq, ha'.sq, hb.sq, hb'.sq, one_kronecker_one, tensor_sub_left, tensor_sub_right]
  rw [show (4 : Op (ι × κ)) = 1 + 1 + 1 + 1 by norm_num]
  noncomm_ring

theorem tsirelson_sq {ρ : Op (ι × κ)} {A A' : Op ι} {B B' : Op κ}
    (hρ : Density ρ) (ha : Binary A) (ha' : Binary A') (hb : Binary B) (hb' : Binary B') :
    mean ρ (bell A A' B B') ^ 2 ≤ 8 := by
  let C := (1 : Op ι) ⊗ₖ B
  let D := (1 : Op ι) ⊗ₖ B'
  have hc : Binary C := binary_right hb
  have hd : Binary D := binary_right hb'
  let t := mean ρ (bell A A' B B') / 2
  have h1 := quadratic_bound hρ (hc.hermitian.add hd.hermitian) (binary_left ha)
    (by simp only [C, D, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one]) t
  have h2 := quadratic_bound hρ (hc.hermitian.sub hd.hermitian) (binary_left ha')
    (by simp only [C, D, sub_mul, mul_sub, ← mul_kronecker_mul, one_mul, mul_one]) t
  have h3 := second_moment_le_one hρ hc
  have h4 := second_moment_le_one hρ hd
  simp only [t, C, D, bell, add_mul, mul_add, sub_mul, mul_sub, ← mul_kronecker_mul,
    one_mul, mul_one, mean_add, mean_sub] at h1 h2 h3 h4 ⊢
  linarith only [h1, h2, h3, h4]

theorem tsirelson {ρ : Op (ι × κ)} {A A' : Op ι} {B B' : Op κ}
    (hρ : Density ρ) (ha : Binary A) (ha' : Binary A') (hb : Binary B) (hb' : Binary B') :
    |mean ρ (bell A A' B B')| ≤ 2 * Real.sqrt 2 := by
  have h := tsirelson_sq hρ ha ha' hb hb'
  rw [← sq_abs] at h
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end Distinctions.Physics
