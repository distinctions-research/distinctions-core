module

public import Distinctions.Observer.RepairLaw
public import Distinctions.Observer.ThreeTests

@[expose] public section

/-!
# Three protected tests force slow repair without a delayed job

The previous test is a signed combination of the three protected tests.
Its output counterpart might not even be a projection. Only symmetry is
needed to move it across a real inner product. Apply the alternating
estimate in reverse, then show that forward repair has the same tail.
-/

noncomputable section
namespace Distinctions.Observer.ThreeRepair

open Finset Alternating PreservedTest LocalRepair RepairLaw

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {K : E →ₗ[ℝ] F} {P Q R : E →ₗ[ℝ] E} {S : E ≃ₗᵢ[ℝ] E} {x : E} {c a u d : ℝ}

/-- Transfer an input identity to a bound on its symmetric output form.
No recurrence or dynamical model is required on the output side. -/
theorem combine (t : ℝ) (hp : Tracks K P a) (hq : Tracks K Q a) (hr : Tracks K R a) :
    Paired K (t • (P-Q) + R) ((2*|t|+1)*a) := by
  obtain ⟨U, hu, _, h₁⟩ := hp.bound
  obtain ⟨V, hv, _, h₂⟩ := hq.bound
  obtain ⟨W, hw, _, h₃⟩ := hr.bound
  refine ⟨t • (U-V) + W, ?_, fun v => ?_⟩
  · intro y z
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, hu y z, hv y z, hw y z]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      map_add, map_smul, map_sub]
    rw [show t • (K (P v) - K (Q v)) + K (R v) - (t • (U (K v) - V (K v)) + W (K v)) =
      t • ((K (P v) - U (K v)) - (K (Q v) - V (K v))) + (K (R v) - W (K v)) by
        simp only [smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h₄ := (norm_sub_le _ _).trans (add_le_add (h₁ v) (h₂ v))
    linarith only [mul_le_mul_of_nonneg_left h₄ (abs_nonneg t), h₃ v]

theorem previous (stroke : ∀ y, S y + S.symm y = (2*c) • y)
    (hp : Tracks K P a) (hq : Tracks K (nextTest P S) a)
    (hr : Tracks K (nextTest (nextTest P S) S) a) :
    Paired K (nextTest P S.symm) ((2*|4*c^2-1|+1)*a) := by
  let A := S.toLinearEquiv.toLinearMap
  let B := S.symm.toLinearEquiv.toLinearMap
  have hi : B * A = 1 := LinearMap.ext (fun y => S.symm_apply_apply y)
  have hs : A + B = (2*c) • (1 : Module.End ℝ E) := LinearMap.ext stroke
  change Paired K (A * P * B) _
  rw [ThreeTests.previous P hi hs, show ThreeTests.probe A B P 2 =
    B * ThreeTests.probe A B P 1 * A from ThreeTests.probe_succ A B P 1,
    ThreeTests.probe, pow_one, pow_one]
  exact combine _ hp hq hr

theorem reverse_tail (stroke : ∀ y, S y + S.symm y = (2*c) • y)
    (hp : Sharp P) (hx : P x = 0) (n : ℕ) :
    ‖(step P S.symm)^[n] x‖ = ‖(step P S)^[n] x‖ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (step_null P S.symm hp _),
      iterate_commute P S stroke hp hx, reverse_norm P S stroke hp (step_iter_null P S hp hx _),
      Function.iterate_succ_apply']

/-- Convert the one-sided leakage into an effective amplitude error. -/
def budget (c a : ℝ) : ℝ := (1 + 4/5 * |4*c^2 - 1|) * a

/-- One ordinary false job per missed route. The advertised test
probabilities are restricted only on definite inputs. -/
structure Ordinary (K : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (S : E ≃ₗᵢ[ℝ] E)
    (x : E) (u a : ℝ) : Prop where
  now : Protects K P a
  next : Protects K (nextTest P S) a
  later : Protects K (nextTest (nextTest P S) S) a
  wrong : ∃ v, ‖v‖ ≤ 1 ∧ P v = P (S x) ∧ ‖K v‖ ≤ u

theorem finite (stroke : ∀ y, S y + S.symm y = (2*c) • y)
    (hp : Sharp P) (hx : P x = 0) (hu : ‖x‖ ≤ 1) (hk : ∀ t, ‖K t‖ ≤ ‖t‖)
    (ha : 0 ≤ a) (h : Ordinary K P S x u a) (n : ℕ) :
    ‖K (S x)‖ ^ 2 ≤ ‖K (S x)‖ * ‖Successor.survivor P S x (2*n)‖ +
      (u + 5 * budget c a) * √(n : ℝ) := by
  have h₀ := tracks hp ha h.now
  have h₁ := tracks (next_sharp P S hp) ha h.next
  have h₂ := tracks (next_sharp _ S (next_sharp P S hp)) ha h.later
  have hJ := previous stroke h₀ h₁ h₂
  have hz : nextTest P S.symm (S x) = 0 := by
    rw [next_apply, S.symm_apply_apply, hx, map_zero]
  have hb := paired_bound P _ (by positivity) hp (next_sharp P S.symm hp) ha hk h₀ hJ
    (show ‖S x‖ ≤ 1 by simpa using hu) hz n
  have rev (v : E) : S.symm v + S.symm.symm v = (2*c) • v := (add_comm _ _).trans (stroke v)
  have ht : ‖path P (nextTest P S.symm) (S x) n‖ = ‖(step P S)^[2*n] x‖ :=
    (survival_identity P S.symm rev hp hx n).trans (reverse_tail stroke hp hx _)
  rw [ht] at hb
  obtain ⟨v, hv, he, hw⟩ := h.wrong
  have hf : ‖K (P (S x))‖ ≤ u+a := by
    rw [← he]
    exact (track_norm P h₀ v).trans (add_le_add hw (mul_le_of_le_one_right ha hv))
  rw [Successor.survivor, hx, sub_zero]
  refine hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
  unfold budget
  linarith only [hf]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Service above the hit-only ceiling forces a long tail even without
a delayed comparison. No exceptional stroke angle is excluded. -/
theorem service (P : ι → E →ₗ[ℝ] E) (S : ι → E ≃ₗᵢ[ℝ] E) (x : ι → E)
    (stroke : ∀ i y, S i y + (S i).symm y = (2*c) • y)
    (hp : ∀ i, Sharp (P i)) (hx : ∀ i, P i (x i) = 0) (hu : ∀ i, ‖x i‖ ≤ 1)
    (K : E →ₗ[ℝ] F) (hk : ∀ t, ‖K t‖ ≤ ‖t‖) (ha : 0 ≤ a)
    (h : ∀ i, Ordinary K (P i) (S i) (x i) u a) (hit : E) {goal b : ℝ}
    (hh : ‖hit‖ ≤ b) (hs : goal ≤ ‖K (hit + ∑ i, S i (x i))‖)
    (hd : 0 < d) (gap : (Fintype.card ι : ℝ) * d ≤ goal-b)
    (pos : 0 < u^2 + (budget c a)^2) (small : 104*(u^2 + (budget c a)^2) ≤ d^4) :
    ∃ i, ∃ N : ℕ, d^4/(104*(u^2+(budget c a)^2)) ≤ (N : ℝ) ∧
      d^2/4 ≤ ‖Successor.survivor (P i) (S i) (x i) N‖ ^ 2 ∧
      d^6/(416*(u^2+(budget c a)^2)) ≤ duration (P i) (S i) (x i) N := by
  obtain ⟨i, hm⟩ := route (scale := 1) (threshold := d) K (fun i => S i (x i)) hit hk hh hs
    (by simpa using gap)
  rw [abs_one, one_mul] at hm
  refine ⟨i, from_window (hp i) (S i) (x i) hd pos small ?_⟩
  intro n hn
  have hf := finite (stroke i) (hp i) (hx i) (hu i) hk ha (h i) n
  apply le_of_mul_le_mul_left _ (hd.trans_le hm)
  nlinarith only [hf, hn, mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ 2*‖K (S i (x i))‖ + d by positivity)]

end Distinctions.Observer.ThreeRepair
