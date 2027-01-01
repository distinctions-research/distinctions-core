module

public import Distinctions.Physics.CHSH

@[expose] public section

/-!
# Splitting the witness axis
For any two traceless, Hermitian source reflections A,A', their sum S
and difference T anticommute. Resolve a third spin W into the component
parallel to S and its orthogonal remainder. This avoids choosing a full
Bloch frame, even when two of the axes coincide.
-/

noncomputable section

namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

/-- The anticommutator of two traceless Hermitian qubit matrices is a real scalar. -/
theorem scalar_anticommutator {S W : Qubit} (hs : S.IsHermitian) (hw : W.IsHermitian)
    (hs0 : S.trace = 0) (hw0 : W.trace = 0) : ∃ c : ℝ, S * W + W * S = c • (1 : Qubit) := by
  let H := S * W + W * S
  have hH : H.IsHermitian := by
    simp only [IsHermitian, H, conjTranspose_add, conjTranspose_mul, hs.eq, hw.eq, add_comm]
  obtain ⟨c, hc⟩ := Complex.conj_eq_iff_real.mp (show star (H 0 0) = H 0 0 from
    congrArg (fun M : Qubit => M 0 0) hH.eq)
  refine ⟨c, ?_⟩
  have es : S 1 1 = -S 0 0 := by
    symm
    simpa only [trace, Fin.sum_univ_two, diag_apply, add_eq_zero_iff_neg_eq] using hs0
  have ew : W 1 1 = -W 0 0 := by
    symm
    simpa only [trace, Fin.sum_univ_two, diag_apply, add_eq_zero_iff_neg_eq] using hw0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.real_smul, ← hc, H, mul_apply, Fin.sum_univ_two, es, ew, one_apply] <;> ring

/-- V is perpendicular to S, U is parallel to S (and hence perpendicular to T).
Degenerate axes are allowed. -/
theorem split_axis {S T W : Qubit} (hs : S.IsHermitian) (hw : W.IsHermitian)
    (hs0 : S.trace = 0) (hw0 : W.trace = 0) (hst : S * T + T * S = 0) :
    ∃ U V : Qubit, U.IsHermitian ∧ V.IsHermitian ∧ U + V = W ∧
      S * V + V * S = 0 ∧ T * U + U * T = 0 ∧ U * V + V * U = 0 := by
  obtain ⟨a, ha⟩ := scalar_anticommutator hs hw hs0 hw0
  obtain ⟨c, hc⟩ := scalar_anticommutator hs hs hs0 hs0
  by_cases hz : c = 0
  · rw [hz, zero_smul, ← two_smul ℝ] at hc
    have hss : S * S = 0 := (smul_eq_zero.mp hc).resolve_left (by norm_num)
    have hsz : S = 0 := conjTranspose_mul_self_eq_zero.mp (by rw [hs.eq, hss])
    refine ⟨0, W, isHermitian_zero, hw, ?_⟩
    simp [hsz]
  let U := (a / c) • S
  have hu : U.IsHermitian := by simp [U, IsHermitian, hs.eq]
  have hv : S * (W - U) + (W - U) * S = 0 := by
    calc
      _ = (S * W + W * S) - (a / c) • (S * S + S * S) := by
        simp only [U, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add]
        abel
      _ = 0 := by rw [ha, hc, smul_smul, div_mul_cancel₀ a hz, sub_self]
  refine ⟨U, W - U, hu, hw.sub hu, by abel, hv, ?_, ?_⟩
  · rw [add_comm] at hst
    rw [show U = (a / c) • S from rfl, smul_mul_assoc, mul_smul_comm, ← smul_add, hst, smul_zero]
  · change ((a / c) • S) * (W - U) + (W - U) * ((a / c) • S) = 0
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hv, smul_zero]

end Distinctions.Physics
