module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One input and a balanced return

For two linear isometries on a real or complex inner product space, one port
returns the half-sum to the next round. The other carries away the half-difference.
We assume the escaped packets never return. Their squared norms add over the
finite observation period. Normalizing the input gives a probability statement.

The exact criterion tests the orbit of the first route alone. The final estimate
compares the actually returned packets to that orbit even when loss is positive.
-/

namespace Distinctions.Observer.ReturnLoss

open Finset

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U V : E →ₗᵢ[𝕜] E)

/-- The amplitude fed back into the apparatus. -/
def K (x : E) : E := (2 : 𝕜)⁻¹ • (U x + V x)

/-- The amplitude sent to the unused rail in this round. -/
def L (x : E) : E := (2 : 𝕜)⁻¹ • (U x - V x)

/-- Total squared norm sent away during rounds zero through N − 1. -/
def loss (ψ : E) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, ‖L U V ((K U V)^[k] ψ)‖ ^ 2

theorem split (x : E) : K U V x + L U V x = U x := by
  rw [K, L, ← smul_add, add_add_sub_cancel, ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]

/-- Conservation at a single balanced splitter follows from the parallelogram law. -/
theorem one_step (x : E) : ‖K U V x‖ ^ 2 + ‖L U V x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := parallelogram_law_with_norm 𝕜 (U x) (V x)
  rw [U.norm_map, V.norm_map] at h
  simp only [K, L, norm_smul, norm_inv, RCLike.norm_ofNat]
  linarith

/-- The finite loss telescope holds without normalizing the input. -/
theorem telescope (ψ : E) (N : ℕ) :
    ‖(K U V)^[N] ψ‖ ^ 2 + loss U V ψ N = ‖ψ‖ ^ 2 := by
  induction N with
  | zero => simp [loss]
  | succ n ih =>
    unfold loss at ih ⊢
    rw [Function.iterate_succ_apply', sum_range_succ]
    linarith [one_step U V ((K U V)^[n] ψ)]

/-- A unit input survives with probability one minus the accumulated loss. -/
theorem survival {ψ : E} (hψ : ‖ψ‖ = 1) (N : ℕ) :
    ‖(K U V)^[N] ψ‖ ^ 2 = 1 - loss U V ψ N := by
  rw [eq_sub_iff_add_eq, telescope, hψ, one_pow]

theorem loss_mono (ψ : E) : Monotone (loss U V ψ) := by
  intro m n hmn
  exact sum_le_sum_of_subset_of_nonneg (range_mono hmn) (fun _ _ _ => sq_nonneg _)

/-- Zero total loss is equivalent to agreement at every packet actually tested. -/
theorem loss_eq_zero_iff (ψ : E) (N : ℕ) :
    loss U V ψ N = 0 ↔ ∀ k < N, U ((K U V)^[k] ψ) = V ((K U V)^[k] ψ) := by
  unfold loss
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [L, smul_eq_zero, sub_eq_zero]

/-- When the routes agree on each entering packet, feedback follows U alone. -/
theorem iterate_eq (ψ : E) {N : ℕ}
    (h : ∀ k < N, U ((K U V)^[k] ψ) = V ((K U V)^[k] ψ)) :
    (K U V)^[N] ψ = U^[N] ψ := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (⇑U)]
    have hz : L U V ((K U V)^[n] ψ) = 0 := by
      simp [L, h n (Nat.lt_succ_self n)]
    rw [← add_zero (K U V _), ← hz, split, ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

/-- Exact persistence from this birth is equivalent to agreement on the first
N points of the unperturbed U-orbit, even for a zero-length experiment. -/
theorem persistence_iff_orbit (ψ : E) (N : ℕ) :
    ‖(K U V)^[N] ψ‖ ^ 2 = ‖ψ‖ ^ 2 ↔ ∀ k < N, U (U^[k] ψ) = V (U^[k] ψ) := by
  constructor
  · intro h k hk
    have hz : loss U V ψ N = 0 := by linarith [telescope U V ψ N]
    have agree := (loss_eq_zero_iff U V ψ N).mp hz
    rw [← iterate_eq U V ψ (N := k) (fun i hi => agree i (hi.trans hk))]
    exact agree k hk
  · intro agree
    suffices h : (K U V)^[N] ψ = U^[N] ψ by
      rw [h]
      clear h agree
      induction N with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', U.norm_map, ih]
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (⇑U),
        ih (fun i hi => agree i (Nat.lt_succ_of_lt hi)), K, ← agree n (Nat.lt_succ_self n),
        ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]

/-- The same criterion on every linear combination of the tested orbit points. -/
theorem persistence_iff_span (ψ : E) (N : ℕ) :
    ‖(K U V)^[N] ψ‖ ^ 2 = ‖ψ‖ ^ 2 ↔
      Set.EqOn U V (Submodule.span 𝕜 (Set.range fun i : Fin N => U^[i.val] ψ) : Set E) := by
  rw [persistence_iff_orbit, LinearMap.eqOn_span_iff]
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact h i.val i.isLt
  · intro h k hk
    exact h (Set.mem_range_self (f := fun i : Fin N => U^[i.val] ψ) ⟨k, hk⟩)

/-- One seed with a spanning finite orbit suffices to test equality everywhere. -/
theorem persistence_iff_eq_of_spanning (ψ : E) (N : ℕ)
    (hspan : Submodule.span 𝕜 (Set.range fun i : Fin N => U^[i.val] ψ) = ⊤) :
    ‖(K U V)^[N] ψ‖ ^ 2 = ‖ψ‖ ^ 2 ↔ U = V := by
  rw [persistence_iff_span, hspan]
  constructor
  · exact fun h => LinearIsometry.ext (fun _ => h Submodule.mem_top)
  · rintro rfl
    exact Set.eqOn_refl _ _

/-- Feedback injects one discrepancy per step. U transports the preceding
discrepancy without changing its norm. -/
theorem orbit_error_le_sum (ψ : E) (n : ℕ) :
    dist (U^[n] ψ) ((K U V)^[n] ψ) ≤
      ∑ k ∈ range n, ‖L U V ((K U V)^[k] ψ)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (K U V), sum_range_succ]
    refine (dist_triangle _ (U ((K U V)^[n] ψ)) _).trans ?_
    rw [U.isometry.dist_eq]
    refine add_le_add ih (le_of_eq ?_)
    rw [dist_eq_norm, ← split, add_sub_cancel_left]

/-- A pointwise stability estimate using only the loss up to that point. -/
theorem orbit_error_sq (ψ : E) (n : ℕ) :
    dist (U^[n] ψ) ((K U V)^[n] ψ) ^ 2 ≤ (n : ℝ) * loss U V ψ n := by
  have h := orbit_error_le_sum U V ψ n
  refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
  simpa [loss] using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ))
    (fun k => ‖L U V ((K U V)^[k] ψ)‖)

/-- Squared Frobenius bound for the two lists of orbit columns. This includes
the case N = 0 and requires no lower bound on a sampling eigenvalue. -/
theorem orbit_error_sum_sq (ψ : E) (N : ℕ) :
    (∑ k ∈ range N, dist (U^[k] ψ) ((K U V)^[k] ψ) ^ 2) ≤
      (N : ℝ) * ((N : ℝ) - 1) / 2 * loss U V ψ N := by
  have sum_idx : (∑ k ∈ range N, (k : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  rw [← sum_idx, Finset.sum_mul]
  refine sum_le_sum (fun k hk => (orbit_error_sq U V ψ k).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (loss_mono U V ψ (mem_range.mp hk).le) (Nat.cast_nonneg k)

end Distinctions.Observer.ReturnLoss
