module

public import Distinctions.Observer.Alternating
public import Distinctions.Observer.Successor

@[expose] public section

/-!
# From two approximate questions to a finite repair tail

For S + S⁻¹ = 2c I, alternating the two negative tests starting at S⁻¹x
gives exactly the survival norm of twice as many local attempts on x.
The proof works on the input space itself, without a spectral resolution.
-/

noncomputable section

namespace Distinctions.Observer.LocalRepair

open Alternating PreservedTest

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (P : E →ₗ[ℝ] E) (S : E ≃ₗᵢ[ℝ] E)

/-- One free stroke followed by a negative answer. -/
def step (x : E) : E := reject P (S x)

/-- The test after one free stroke, in launch coordinates. -/
def nextTest : E →ₗ[ℝ] E :=
  S.symm.toLinearEquiv.toLinearMap ∘ₗ P ∘ₗ S.toLinearEquiv.toLinearMap

theorem step_null (hp : Sharp P) (x : E) : P (step P S x) = 0 := by
  rw [step, reject, map_sub, hp.idem, sub_self]

theorem step_iter_null (hp : Sharp P) {x : E} (hx : P x = 0) (n : ℕ) :
    P ((step P S)^[n] x) = 0 := by
  cases n with
  | zero => exact hx
  | succ n => rw [Function.iterate_succ_apply', step_null P S hp]

theorem next_apply (x : E) : nextTest P S x = S.symm (P (S x)) := rfl

theorem next_sharp (hp : Sharp P) : Sharp (nextTest P S) := by
  constructor
  · intro x
    rw [next_apply, next_apply, S.apply_symm_apply, hp.idem]
  · intro x
    rw [next_apply, S.symm.norm_map, ← S.norm_map (x - _), map_sub, S.apply_symm_apply,
      ← S.norm_map x]
    exact hp.split _

variable {c : ℝ} (stroke : ∀ t, S t + S.symm t = (2*c) • t)

include stroke in
theorem opposite {x : E} (hx : P x = 0) : P (S.symm x) = -P (S x) := by
  rw [eq_sub_of_add_eq' (stroke x), map_sub, map_smul, hx, smul_zero, zero_sub]

include stroke in
theorem reverse_norm (hp : Sharp P) {x : E} (hx : P x = 0) :
    ‖step P S.symm x‖ = ‖step P S x‖ := by
  have hb := hp.split (S.symm x)
  have hf := hp.split (S x)
  rw [opposite P S stroke hx, norm_neg, S.symm.norm_map] at hb
  rw [S.norm_map] at hf
  unfold step reject
  rw [opposite P S stroke hx]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

include stroke in
theorem step_reverse (x : E) :
    step P S.symm x = (2*c) • reject P x - step P S x := by
  unfold step reject
  rw [eq_sub_of_add_eq' (stroke x), map_sub, map_smul, smul_sub]
  abel

include stroke in
theorem step_commute (hp : Sharp P) {x : E} (hx : P x = 0) :
    step P S (step P S.symm x) = step P S.symm (step P S x) := by
  rw [step_reverse P S stroke, step_reverse P S stroke, reject, hx, sub_zero,
    reject, step_null P S hp, sub_zero]
  unfold step reject
  simp only [map_sub, map_smul, smul_sub]
  abel

include stroke in
theorem iterate_commute (hp : Sharp P) {x : E} (hx : P x = 0) (n : ℕ) :
    (step P S)^[n] (step P S.symm x) = step P S.symm ((step P S)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      step_commute P S stroke hp (step_iter_null P S hp hx n)]

theorem one_round (x : E) :
    reject (nextTest P S) (reject P (S.symm x)) = S.symm (step P S (step P S.symm x)) := by
  change reject (nextTest P S) (step P S.symm x) = _
  rw [reject, next_apply]
  conv_rhs => unfold step reject; rw [map_sub, S.symm_apply_apply]
  rfl

include stroke in
theorem survival_identity (hp : Sharp P) {x : E} (hx : P x = 0) (n : ℕ) :
    ‖path P (nextTest P S) (S.symm x) n‖ = ‖(step P S)^[2*n] x‖ := by
  induction n generalizing x with
  | zero => exact S.symm.norm_map x
  | succ n ih =>
    have hfirst : path P (nextTest P S) (S.symm x) (n+1) =
        path P (nextTest P S) (S.symm (step P S (step P S.symm x))) n := by
      rw [path, Function.iterate_succ_apply, Function.comp_apply, one_round]
      rfl
    rw [hfirst, ih (step_null P S hp _), ← Function.iterate_succ_apply,
      iterate_commute P S stroke hp hx, reverse_norm P S stroke hp (step_iter_null P S hp hx _),
      ← Function.iterate_succ_apply' (step P S), show 2 * (n+1) = 2*n+1+1 by omega]

include stroke in
/-- Compare the norm observed through K with the probability of missing
the first 2n actual checks. The auxiliary alternating path has disappeared. -/
theorem two_tests (hp : Sharp P) {x : E} (hx : P x = 0) (hu : ‖x‖ ≤ 1)
    {K : E →ₗ[ℝ] F} (hk : ∀ t, ‖K t‖ ≤ ‖t‖) {a : ℝ} (ha : 0 ≤ a)
    (hP : Tracks K P a) (hJ : Tracks K (nextTest P S) a) (n : ℕ) :
    ‖K (S.symm x)‖ ^ 2 ≤ ‖K (S.symm x)‖ * ‖Successor.survivor P S x (2*n)‖ +
      (‖K (P (S x))‖ + 4*a) * √(n : ℝ) := by
  have hy : nextTest P S (S.symm x) = 0 := by
    rw [next_apply, S.apply_symm_apply, hx, map_zero]
  have hb := finite_bound P (nextTest P S) hp (next_sharp P S hp) ha hk hP hJ
    (show ‖S.symm x‖ ≤ 1 by simpa using hu) hy n
  rw [survival_identity P S stroke hp hx, opposite P S stroke hx, map_neg, norm_neg] at hb
  rw [Successor.survivor, hx, sub_zero]
  exact hb

end Distinctions.Observer.LocalRepair
