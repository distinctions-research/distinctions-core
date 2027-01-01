module

public import Distinctions.Physics.WitnessSpin
public import Distinctions.Physics.Reduction

@[expose] public section

/-!
# External-witness cap (The Physics of a Record, Theorem 6)

The upper bound holds on an arbitrary finite-dimensional mixed state. We
use the direct two-row argument from WitnessSpin instead of optimizing
over purifications. Only the specified spin W is required to be projective.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {κ μ : Type} [Fintype κ] [DecidableEq κ]

/-- The probability of opposite outcomes. Each sign effect is (I ± A)/2. -/
def mismatch (ρ : Op (Fin 2 × κ)) (W : Qubit) (E : Op κ) : ℝ :=
  (mean ρ (((1 : Qubit) + W) ⊗ₖ ((1 : Op κ) - E)) +
   mean ρ (((1 : Qubit) - W) ⊗ₖ ((1 : Op κ) + E))) / 4

theorem mismatch_bias {ρ : Op (Fin 2 × κ)} (hρ : Density ρ) (W : Qubit) (E : Op κ) :
    1 - 2 * mismatch ρ W E = mean ρ (W ⊗ₖ E) := by
  simp only [mismatch, tensor_sub_left, tensor_sub_right, add_kronecker, kronecker_add,
    one_kronecker_one, mean_add, mean_sub, hρ.mean_one]
  ring

/-- A bound for commuting tests. No assumption on the correlation between
the two fragments of the witness system is needed. -/
theorem commuting_witness {ρ : Op (Fin 2 × κ)} {A A' W : Qubit} {B B' E : Op κ}
    (hρ : Density ρ) (ha : Binary A) (ha' : Binary A') (hw : Reflection W) (hw0 : W.trace = 0)
    (hb : Binary B) (hb' : Binary B') (he : Binary E)
    (hbe : B * E = E * B) (hbe' : B' * E = E * B') :
    |mean ρ (bell A A' B B')| ≤ Real.sqrt (8 - 4 * mean ρ (W ⊗ₖ E) ^ 2) := by
  have hq : mean ρ (W ⊗ₖ E) ^ 2 ≤ 1 := by
    have hh : (W ⊗ₖ E).IsHermitian := by
      rw [IsHermitian, adjoint_tensor, hw.hermitian.eq, he.hermitian.eq]
    refine (mean_sq_le hρ hh).trans ((weighted_second_moment hρ hw.hermitian he).trans ?_)
    rw [hw.sq, one_kronecker_one, hρ.mean_one]
  refine binary_chsh_of_spin hρ ha ha' hb hb'
    (Real.le_sqrt_of_sq_le (by linarith)) ?_
  intro Q R hQ hR hQ0 hR0
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith only [spin_witness hρ hQ hR hw hQ0 hR0 hw0 hb hb' he hbe hbe']

variable [Fintype μ] [DecidableEq μ]

/-- Theorem 6, upper bound. A, A' act on the source, B, B' on the
accessible fragment κ, E on the external fragment μ. The hypothesis ε
bounds the actual error of E in predicting the outcome of W. -/
theorem external_witness {ρ : Op (Fin 2 × κ × μ)} {A A' W : Qubit} {B B' : Op κ}
    {E : Op μ} {ε : ℝ}
    (hρ : Density ρ) (ha : Binary A) (ha' : Binary A') (hw : Reflection W) (hw0 : W.trace = 0)
    (hb : Binary B) (hb' : Binary B') (he : Binary E)
    (herror : mismatch ρ W ((1 : Op κ) ⊗ₖ E) ≤ ε) (hε : ε ≤ 1 / 2) :
    |mean ρ (bell A A' (B ⊗ₖ (1 : Op μ)) (B' ⊗ₖ (1 : Op μ)))| ≤
      2 * Real.sqrt (1 + 4 * ε * (1 - ε)) := by
  have h := commuting_witness hρ ha ha' hw hw0 (binary_left hb) (binary_left hb')
    (binary_right he) (by simp only [← mul_kronecker_mul, one_mul, mul_one])
    (by simp only [← mul_kronecker_mul, one_mul, mul_one])
  have hbias : 1 - 2 * ε ≤ mean ρ (W ⊗ₖ ((1 : Op κ) ⊗ₖ E)) := by
    rw [← mismatch_bias hρ]
    linarith
  have hs := pow_le_pow_left₀ (show 0 ≤ 1 - 2 * ε by linarith) hbias 2
  refine h.trans ?_
  calc
    _ ≤ Real.sqrt (4 * (1 + 4 * ε * (1 - ε))) := Real.sqrt_le_sqrt (by linarith)
    _ = _ := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]

end Distinctions.Physics
