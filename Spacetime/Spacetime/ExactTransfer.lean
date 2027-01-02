module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact transfer between two finite banks

The sole dynamical premise used below is commutation of a transfer with
the generator.  The conclusions concern the complete diagonal blocks.
-/

open Matrix
namespace ExactTransfer

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]
variable {A B C D V W T : Matrix ι ι 𝕜}

/-- Read the lower left block of the commutation identity. -/
theorem intertwine
    (hcomm : fromBlocks A C D B * fromBlocks 0 W V 0 =
      fromBlocks 0 W V 0 * fromBlocks A C D B) :
    B * V = V * A := by
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at hcomm
  simpa using hcomm.2.2.1

/-- All power traces agree, including the second moment. -/
theorem power_trace_eq (h : B * V = V * A) (hleft : T * V = 1) (m : ℕ) :
    trace (A ^ m) = trace (B ^ m) := by
  have hright : V * T = 1 := mul_eq_one_comm.mp hleft
  have hp : B ^ m * V = V * A ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, ← pow_succ]
  calc
    trace (A ^ m) = trace (T * (V * A ^ m)) := by rw [← Matrix.mul_assoc, hleft, one_mul]
    _ = trace (T * (B ^ m * V)) := by rw [hp]
    _ = trace (B ^ m * V * T) := trace_mul_comm _ _
    _ = trace (B ^ m) := by rw [Matrix.mul_assoc, hright, mul_one]

/-- A common generator profile leaves no mixed coefficient when its
second trace moment is nonzero. -/
theorem scalar_split [CharZero 𝕜] {J h : 𝕜} {K : Matrix ι ι 𝕜}
    (hK : trace (K ^ 2) ≠ 0)
    (hm : trace (((J + h) • K) ^ 2) = trace (((J - h) • K) ^ 2)) :
    J * h = 0 := by
  simp only [pow_two, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul] at hm
  rw [pow_two] at hK
  have heq : (4 : 𝕜) * (J * h) * trace (K * K) = 0 := by
    calc
      _ = (J + h) * ((J + h) * trace (K * K)) -
          (J - h) * ((J - h) * trace (K * K)) := by ring
      _ = 0 := sub_eq_zero.mpr hm
  exact (mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hK)).resolve_left
    (by norm_num)

section Unitary
variable [StarRing 𝕜]

/-- A vanishing first diagonal block of a square isometry forces the
second diagonal block to vanish when the banks have equal size. -/
theorem complete_swap
    (hu : (fromBlocks 0 W V T)ᴴ * fromBlocks 0 W V T = 1) :
    T = 0 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at hu
  have hv : Vᴴ * V = 1 := by simpa using hu.1
  have hv' : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  have hz : Vᴴ * T = 0 := by simpa using hu.2.1
  have ht : T = 0 := by
    calc
      T = (V * Vᴴ) * T := by rw [hv', one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, hz, mul_zero]
  have hw : Wᴴ * W = 1 := by simpa [ht] using hu.2.2.2
  exact ⟨ht, hv, hv', hw, mul_eq_one_comm.mp hw⟩

/-- One-sided exact retirement and generator commutation suffice. -/
theorem transfer_forces_split [CharZero 𝕜] {J h : 𝕜} {K : Matrix ι ι 𝕜}
    (hK : trace (K ^ 2) ≠ 0)
    (hu : (fromBlocks 0 W V T)ᴴ * fromBlocks 0 W V T = 1)
    (hcomm : fromBlocks ((J + h) • K) C D ((J - h) • K) * fromBlocks 0 W V T =
      fromBlocks 0 W V T * fromBlocks ((J + h) • K) C D ((J - h) • K)) :
    J * h = 0 := by
  obtain ⟨ht, hv, _⟩ := complete_swap hu
  rw [ht] at hcomm
  exact scalar_split hK (power_trace_eq (intertwine hcomm) hv 2)

end Unitary

#print axioms intertwine
#print axioms power_trace_eq
#print axioms scalar_split
#print axioms complete_swap
#print axioms transfer_forces_split

end ExactTransfer
