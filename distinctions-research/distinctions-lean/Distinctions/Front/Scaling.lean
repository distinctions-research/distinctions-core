module

public import Distinctions.Front.Relay

@[expose] public section

/-!
# Vanishing beyond a finite linear cone

A circuit family can change state space, number of time slices, generators,
and number of commands at each scale. The bound uses no dimension factor.
For jumps of size k > 0 choose the exponential weight 1/k. At action bN
and separation rN the signal vanishes for r > e k b. This deliberately
coarse estimate does not identify an optimal speed.
-/
noncomputable section
namespace Distinctions.Front
open Filter Topology

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
/-- The response can include the contributions of many sources. Any
additional exponential growth must be accounted for in the exponent. -/
theorem exponential_decay {z : ℕ → Y} {C a : ℝ}
    (ha : a < 0) (h : ∀ᶠ n in atTop, ‖z n‖ ≤ C * Real.exp (a * n)) :
    Tendsto z atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.exp (a * n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg ha).mpr
      tendsto_natCast_atTop_atTop)
  exact squeeze_zero_norm' h (by simpa using hl.const_mul C)

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, NormedSpace ℝ (E n)] [∀ n, CompleteSpace (E n)]
  {I J : ℕ → Type*} [∀ n, Fintype (J n)]

/-- A finite front for noncommuting, piecewise-constant generators.
Both the norm bound and the support conditions refer to the full state,
including controllers and internal routes. The times need not be uniform. -/
theorem scaled_circuit
    (X : ∀ n, ℝ → Set (E n)) (x : ∀ n, E n) (D : ∀ n, E n →L[ℝ] Y)
    (G : ∀ n, I n → J n → E n →L[ℝ] E n) (t : ∀ n, I n → ℝ)
    (w : ∀ n, List (I n)) (p q : ℕ → ℝ) {C k b r : ℝ}
    (h : ∀ n i j, Jump (X n) (G n i j) k) (hk : 0 < k)
    (hx : ∀ n, x n ∈ X n (p n)) (hd : ∀ n, Beyond (X n) (D n) (q n))
    (hn : ∀ᶠ n in atTop, ‖D n‖ * ‖x n‖ ≤ C)
    (ha : ∀ᶠ n in atTop,
      ((w n).map fun i => |t n i| * ∑ j, ‖G n i j‖).sum ≤ b * n)
    (hs : ∀ᶠ n in atTop, r * n ≤ q n - p n) (hr : Real.exp 1 * k * b < r) :
    let U := fun n i => NormedSpace.exp ℝ (t n i • ∑ j, G n i j)
    Tendsto (fun n => D n (((w n).map (U n)).prod (x n))) atTop (𝓝 0) := by
  intro U
  have hm : b * Real.exp 1 < k⁻¹ * r := by
    rw [← div_eq_inv_mul, lt_div_iff₀ hk]
    exact (show b * Real.exp 1 * k = Real.exp 1 * k * b by ring).trans_lt hr
  refine exponential_decay (C:=C) (sub_neg.mpr hm) ?_
  filter_upwards [hn,ha,hs] with n hn ha hs
  have hθ := (inv_pos.mpr hk).le
  have hb := circuit (G n) (t n) k (h n) (w n) hθ (hx n) (hd n)
  dsimp only at hb
  rw [inv_mul_cancel₀ hk.ne'] at hb
  refine hb.trans (mul_le_mul hn (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    ((by positivity : 0 ≤ ‖D n‖ * ‖x n‖).trans hn))
  refine (sub_le_sub (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hs hθ)).trans ?_
  exact le_of_eq (by ring)

omit [NormedSpace ℝ Y] in
/-- Each scalar tally supplies an independent half-space test. A response
with nonzero limit must pass all of them, even for an infinite test family. -/
theorem intersection {L : Type*} (a : L → ℝ) {z : ℕ → Y} {y : Y}
    (hy : Tendsto z atTop (𝓝 y)) (hne : y ≠ 0)
    (h : ∀ l, ∃ C : ℝ, ∀ᶠ n in atTop, ‖z n‖ ≤ C * Real.exp (a l * n)) :
    ∀ l, 0 ≤ a l := by
  intro l
  obtain ⟨_,hc⟩ := h l
  exact le_of_not_gt (fun hn => hne (tendsto_nhds_unique hy (exponential_decay hn hc)))

end Distinctions.Front
