module

public import Distinctions.Observer.Retirement

@[expose] public section

/-!
# When an unread first hit has no missing ages

The input is the part still waiting after the initial test. At each step
C keeps the surviving amplitude and B collects a first hit. Monitoring
separates the hit ages, so that the recorded weights add. A finite
orthogonal decomposition of this launch into eigenvectors of C suffices.
The decomposition may have dark components that never arrive.
-/

noncomputable section

namespace Distinctions.Observer.FirstHit

open Finset Retirement
open scoped ComplexInnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (C : E →ₗ[ℂ] E) (B : E →ₗ[ℂ] F)

/-- Total probability is conserved across the two outputs. -/
def Conserves : Prop := ∀ x, ‖C x‖ ^ 2 + ‖B x‖ ^ 2 = ‖x‖ ^ 2

/-- Index n represents n misses followed by a first hit at age n+1. -/
def mass (x : E) (n : ℕ) : ℝ := ‖B (C^[n] x)‖ ^ 2

theorem telescope (h : Conserves C B) (x : E) (N : ℕ) :
    ‖C^[N] x‖ ^ 2 + ∑ n ∈ range N, mass C B x n = ‖x‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Function.iterate_succ_apply', mass]
    linarith [h (C^[n] x)]

/-- A single survival ratio gives a geometric law even when the surviving
state changes at every step. -/
theorem geometric (h : Conserves C B) (x : E) {q : ℝ}
    (hr : ∀ k, ‖C (C^[k] x)‖ ^ 2 = q * ‖C^[k] x‖ ^ 2) (n : ℕ) :
    mass C B x n = (1-q) * q^n * ‖x‖ ^ 2 := by
  have he : ‖C^[n] x‖ ^ 2 = q^n * ‖x‖ ^ 2 := by
    induction n with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hr, ih, pow_succ']; ring
  unfold mass
  have hb := h (C^[n] x)
  rw [hr, he] at hb
  linarith

variable [Fintype ι] (z : ι → ℂ) (v : ι → E)

/-- The survival norm is a moment of the squared eigenvalue magnitudes. -/
theorem survival (hv : ∀ i, C (v i) = z i • v i)
    (ho : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0) (n : ℕ) :
    ‖C^[n] (∑ i, v i)‖ ^ 2 = ∑ i, (‖z i‖ ^ 2)^n * ‖v i‖ ^ 2 := by
  classical
  have hx := readout_packet C (LinearMap.id : E →ₗ[ℂ] E) univ z v (fun i _ => hv i) n
  simp only [LinearMap.id_apply, packet] at hx
  rw [hx]
  apply Complex.ofReal_injective
  have key (w : E) : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K w).symm
  rw [key, sum_inner, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i]
  · rw [← key, norm_smul, mul_pow, norm_pow, ← pow_mul,
      Nat.mul_comm, pow_mul]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, ho i j hji.symm, mul_zero, mul_zero]
  · simp

/-- Mixed first-hit law. Eigenvalues of modulus one contribute zero. -/
theorem mixture (h : Conserves C B) (hv : ∀ i, C (v i) = z i • v i)
    (ho : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0) (n : ℕ) :
    mass C B (∑ i, v i) n =
      ∑ i, (1-‖z i‖ ^ 2) * (‖z i‖ ^ 2)^n * ‖v i‖ ^ 2 := by
  have hb := h (C^[n] (∑ i, v i))
  rw [← Function.iterate_succ_apply' (⇑C), survival C z v hv ho, survival C z v hv ho] at hb
  rw [mass, eq_sub_of_add_eq' hb, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ _ n]
  ring

/-- When one delayed hit is possible, all positive ages occur.
The strictly positive real part rules out an occupied zero eigenvalue. -/
theorem all_ages (h : Conserves C B) (hv : ∀ i, C (v i) = z i • v i)
    (ho : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0)
    (hc : ∀ x, x ≠ 0 → 0 < ⟪x, C x⟫.re)
    {m : ℕ} (hm : 0 < mass C B (∑ i, v i) m) (n : ℕ) :
    0 < mass C B (∑ i, v i) n := by
  have he (k : ℕ) : mass C B (∑ i, v i) k = ∑ i, ‖B (v i)‖ ^ 2 * (‖z i‖ ^ 2)^k := by
    rw [mixture C B z v h hv ho]
    refine sum_congr rfl fun i _ => ?_
    have hbi := h (v i)
    rw [hv i, norm_smul, mul_pow] at hbi
    rw [eq_sub_of_add_eq' hbi]
    ring
  rw [he] at hm ⊢
  obtain ⟨i, hpos⟩ : ∃ i, 0 < ‖B (v i)‖ ^ 2 * (‖z i‖ ^ 2)^m := by
    by_contra! hnp
    exact (not_le.mpr hm) (sum_nonpos fun i _ => hnp i)
  have hbi : B (v i) ≠ 0 := by
    intro hx
    simp [hx] at hpos
  have hvi : v i ≠ 0 := by
    intro hx
    simp [hx] at hbi
  have hzi : z i ≠ 0 := by
    intro hx
    have hc' := hc (v i) hvi
    simp [hv i, hx] at hc'
  exact lt_of_lt_of_le (mul_pos (pow_pos (norm_pos_iff.mpr hbi) 2)
    (pow_pos (pow_pos (norm_pos_iff.mpr hzi) 2) n))
    (single_le_sum (f := fun j => ‖B (v j)‖ ^ 2 * (‖z j‖ ^ 2)^n)
      (fun j _ => by positivity) (mem_univ i))

end Distinctions.Observer.FirstHit
