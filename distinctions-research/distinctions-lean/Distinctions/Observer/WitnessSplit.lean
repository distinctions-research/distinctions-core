module

public import Distinctions.Observer.WitnessStates
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-!
# A residual direction yields two actual preparations

Diagonalize a nonzero real symmetric difference of trace zero. Normalize
its two parts independently and use the spectral sign as a sharp readout.
-/
namespace Distinctions.Observer.Witness.Split
open Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

def diag (U : Mat n) (x : n → ℝ) := U * diagonal x * Uᴴ

theorem mult {U : Mat n} (u : Uᴴ * U = 1) (x y : n → ℝ) :
    diag U x * diag U y = diag U (fun i => x i * y i) := by
  unfold diag
  rw [← mul_assoc, ← mul_assoc, mul_assoc (U * diagonal x) Uᴴ, u, mul_one,
    mul_assoc U, diagonal_mul_diagonal]

theorem signs (U : Mat n) (u : Uᴴ * U = 1) (v : U * Uᴴ = 1) (x : n → ℝ) :
    ∃ P N Z : Mat n, P.PosSemidef ∧ N.PosSemidef ∧ Sharp Z ∧
      P - N = diag U x ∧ P*Z = P ∧ N*Z = -N := by
  let p (i : n) := max (x i) 0
  let q (i : n) := max (-x i) 0
  let s (i : n) : ℝ := if 0 ≤ x i then 1 else -1
  refine ⟨diag U p,diag U q,diag U s,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · exact (posSemidef_diagonal_iff.mpr (fun i => le_max_right (x i) 0)).mul_mul_conjTranspose_same U
  · exact (posSemidef_diagonal_iff.mpr (fun i => le_max_right (-x i) 0)).mul_mul_conjTranspose_same U
  · have h := isHermitian_diagonal_of_self_adjoint s (by exact star_trivial _)
    show (diag U s)ᴴ = _
    rw [diag, conjTranspose_mul, conjTranspose_mul, h.eq, conjTranspose_conjTranspose, mul_assoc]
  · rw [mult u, show (fun i => s i * s i) = fun _ => (1 : ℝ) by
        funext i; unfold s; split <;> simp, diag, diagonal_one, mul_one, v]
  · have e : (fun i => p i - q i) = x := by
      funext i
      unfold p q
      rcases le_total (x i) 0 with h|h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    rw [diag, diag, ← sub_mul, ← mul_sub, diagonal_sub, e]; rfl
  · have e : (fun i => p i * s i) = p := by
      funext i
      unfold s p
      split
      · exact mul_one _
      · rename_i h; rw [max_eq_right (le_of_not_ge h), zero_mul]
    rw [mult u, e]
  · have e : (fun i => q i * s i) = fun i => -q i := by
      funext i
      unfold s q
      split
      · rename_i h; rw [max_eq_right (neg_nonpos.mpr h), zero_mul, neg_zero]
      · rw [mul_neg, mul_one]
    rw [mult u, e, diag, ← diagonal_neg, mul_neg, neg_mul]; rfl

theorem decompose {D : Mat n} (h : D.IsHermitian) :
    ∃ P N Z : Mat n, P.PosSemidef ∧ N.PosSemidef ∧ Sharp Z ∧
      P - N = D ∧ P*Z = P ∧ N*Z = -N := by
  let U := h.eigenvectorUnitary
  have e : D = diag U.val h.eigenvalues := by
    simpa [diag, U, Function.comp_def] using h.spectral_theorem
  rw [e]
  exact signs U.val U.property.1 U.property.2 _

theorem direction {D : Mat n} (h : D.IsHermitian) (tr : D.trace = 0) (ne : D ≠ 0) :
    ∃ U V Z : Mat n, ∃ t : ℝ, State U ∧ State V ∧ Sharp Z ∧
      U-V = t • D ∧ ((U-V)*Z).trace = 2 := by
  obtain ⟨P,N,Z,p,q,z,d,a,b⟩ := decompose h
  have same : P.trace = N.trace := sub_eq_zero.mp (by rw [← trace_sub, d, tr])
  have nz : P.trace ≠ 0 := by
    intro bad
    have r : P = 0 := by
      by_contra e
      exact (trace_pos p e).ne' bad
    have s : N = 0 := by
      by_contra e
      exact (trace_pos q e).ne' (same.symm.trans bad)
    exact ne (by rw [← d, r, s, sub_self])
  have u := normalized p (fun e => nz (by rw [e,trace_zero]))
  have v := normalized q (fun e => nz (by rw [same,e,trace_zero]))
  refine ⟨_,_,Z,P.trace⁻¹,u,v,z,?_,?_⟩
  · rw [normState, normState, ← same, ← smul_sub, d]
  · have up : normState P * Z = normState P := by rw [normState, Matrix.smul_mul, a]
    have vn : normState N * Z = -normState N := by rw [normState, Matrix.smul_mul, b, smul_neg]
    rw [sub_mul, up, vn, trace_sub, trace_neg, u.2, v.2]
    norm_num

end
end Distinctions.Observer.Witness.Split
