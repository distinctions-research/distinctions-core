module

public import Distinctions.Observer.QuietBranch
public import Distinctions.Observer.PhaseFilter

@[expose] public section

/-!
# A bound on coherent returns from local conditions at each step

V k embeds the nominal system at time k. After removing the marked input
columns, the ordinary output follows the missed projection plus a fresh
launch. The launch lies in the next marked input and is orthogonal to
the ordinary output. After a launch the full evolution may return to
the ordinary sector at any time.
-/

noncomputable section
namespace Distinctions.Observer.MarkedReturn

open PhaseFilter QuietBranch PreservedTest Finset
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [InnerProductSpace ℝ F]

structure Model (P : ℕ → E →ₗ[ℝ] E) (V : ℕ → E →ₗᵢ[ℝ] F)
    (A B : ℕ → F →ₗ[ℂ] F) : Prop where
  sharp : ∀ i, Sharp (P i)
  energy : ∀ i y, ‖A i y‖ ^ 2 + ‖B i y‖ ^ 2 = ‖y‖ ^ 2
  split : ∀ i y, ⟪A i y, B i y⟫_ℂ = 0
  launch : ∀ i y, ∃ e : F, A i (V i y) = V (i+1) (y - P i y) + e ∧
    A (i+1) e = 0 ∧ ∀ z, ⟪V (i+1) z, e⟫_ℝ = 0

variable {P : ℕ → E →ₗ[ℝ] E} {V : ℕ → E →ₗᵢ[ℝ] F}
  {A B : ℕ → F →ₗ[ℂ] F} (H : Model P V A B) (x : E)

include H

theorem unmarked (n : ℕ) :
    ∃ e, quiet A (V 0 x) n = V n (survive P x n) + e ∧
      A n e = 0 ∧ ∀ z, ⟪V n z, e⟫_ℝ = 0 := by
  induction n with
  | zero => exact ⟨0, by simp [quiet, survive], map_zero _, fun z => inner_zero_right _⟩
  | succ n ih =>
    obtain ⟨e, he, hz, _⟩ := ih
    rw [quiet, he, map_add, hz, add_zero, survive]
    exact H.launch n _

/-- The phase register may have any size strictly greater than the horizon. -/
theorem average_error {n m : ℕ} (hn : n < m) :
    meanError A B (V 0 x) (V n x) m n = 2 * (‖x‖^2 - ⟪x, survive P x n⟫_ℝ) := by
  obtain ⟨e,he,_,ho⟩ := unmarked H x n
  have ht (i : ℕ) (_ : i < m) : ‖run A B (V 0 x) (phase m i) n‖ = ‖V n x‖ := by
    rw [norm_run A B _ H.energy H.split (unit_phase (Nat.zero_le n |>.trans_lt hn) i),
        (V 0).norm_map, (V n).norm_map]
  rw [mean_eq A B _ _ hn ht, he, inner_add_right, ho, add_zero, (V n).norm_map]
  have h := congrArg (fun t : ℝ => t^2) ((V n).norm_map (x - survive P x n))
  dsimp only at h
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, (V n).norm_map, (V n).norm_map] at h
  linarith only [h]

/-- Exact accounting. The two nonnegative remainders show how much
slack the factor four leaves in a given experiment. -/
theorem accounting {n m : ℕ} (hn : n < m) :
    meanError A B (V 0 x) (V n x) m n + ‖x - survive P x n‖^2 +
      ∑ i ∈ range n, ‖P i ((2:ℝ) • x - survive P x i)‖^2 = 4 * budget P x n := by
  have h := balance x H.sharp (1/2) n
  have hk (i : ℕ) : ‖P i ((2:ℝ) • x - survive P x i)‖^2 =
      4 * ‖P i (x - (1/2 : ℝ) • survive P x i)‖^2 := by
    rw [show (2:ℝ) • x - survive P x i = (2:ℝ) • (x - (1/2:ℝ) • survive P x i) by
      rw [smul_sub, smul_smul]; norm_num,
      map_smul, norm_smul, Real.norm_ofNat, mul_pow]
    norm_num
  rw [average_error H x hn, sum_congr rfl (fun i _ => hk i), ← mul_sum]
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at h ⊢
  linarith

theorem bound (n : ℕ) :
    meanError A B (V 0 x) (V n x) (n+1) n ≤ 4 * budget P x n := by
  rw [average_error H x (Nat.lt_succ_self _)]
  exact QuietBranch.overlap x H.sharp n

end Distinctions.Observer.MarkedReturn
