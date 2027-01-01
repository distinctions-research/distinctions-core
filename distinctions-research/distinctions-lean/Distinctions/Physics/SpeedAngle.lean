module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Integrating an endpoint-sensitive speed bound

If f lies in [-1,1] and its squared derivative is bounded by L²(1-f²),
then arcsin ∘ f is L-Lipschitz. We first shrink f slightly. This permits
a direct mean value argument even if the original path touches ±1.
-/

noncomputable section

namespace Distinctions.Physics

open Real Filter
open scoped Topology

private theorem damped_slope {x v L r : ℝ} (hx : |x| ≤ 1) (hL : 0 ≤ L)
    (h : v ^ 2 ≤ L ^ 2 * (1 - x ^ 2)) (hr : 0 ≤ r) (hr' : r < 1) :
    ‖1 / √(1 - (r * x) ^ 2) * (r * v)‖ ≤ L := by
  have hx' : |r * x| < 1 := by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_right hr hx).trans_lt hr'
  have hp : 0 < 1 - (r * x) ^ 2 := by nlinarith [sq_abs (r * x), abs_nonneg (r * x)]
  rw [one_div, inv_mul_eq_div, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (sqrt_pos.mpr hp)]
  apply le_of_sq_le_sq _ (mul_nonneg hL (sqrt_nonneg _))
  rw [sq_abs, mul_pow, mul_pow, sq_sqrt hp.le, mul_pow]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r),
    mul_le_mul_of_nonneg_left hr2 (sq_nonneg L)]

theorem bounded_arcsin_path {f v : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ t, HasDerivAt f (v t) t)
    (hb : ∀ t, |f t| ≤ 1) (hv : ∀ t, v t ^ 2 ≤ L ^ 2 * (1 - f t ^ 2))
    (s t : ℝ) : |arcsin (f t) - arcsin (f s)| ≤ L * |t - s| := by
  let F := fun r : ℝ => |arcsin (r * f t) - arcsin (r * f s)|
  have hc : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) := hc.continuousWithinAt
  suffices F 1 ≤ L * |t - s| by simpa [F] using this
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr' hr
  have hr0 : 0 ≤ r := le_of_lt hr
  have hr1 : r < 1 := hr'
  let g := fun u : ℝ => arcsin (r * f u)
  have hd (u : ℝ) :
      HasDerivAt g (1 / √(1 - (r * f u) ^ 2) * (r * v u)) u := by
    have hu : |r * f u| < 1 := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (hb u)).trans_lt hr1
    exact (hasDerivAt_arcsin (abs_lt.mp hu).1.ne' (abs_lt.mp hu).2.ne).comp u
      ((hf u).const_mul r)
  have hslope (u : ℝ) : ‖deriv g u‖ ≤ L := by
    rw [(hd u).deriv]
    exact damped_slope (hb u) hL (hv u) hr0 hr1
  have hresult := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hd u).differentiableAt) (fun u _ => hslope u)
    (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs] using hresult

/-- Equal-prior binary discrimination bias is half a difference of
expectations. Its angle is at most half the angular separation. -/
theorem bias_angle {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    arcsin (|x - y| / 2) ≤ |arcsin x - arcsin y| / 2 := by
  let a := (arcsin x - arcsin y) / 2
  let b := (arcsin x + arcsin y) / 2
  have h : x - y = 2 * sin a * cos b := by
    simpa only [sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2,
      sin_arcsin (abs_le.mp hy).1 (abs_le.mp hy).2] using sin_sub_sin (arcsin x) (arcsin y)
  have ha : |a| ≤ π / 2 := by
    unfold a
    rw [abs_le]
    constructor <;> linarith [(arcsin_mem_Icc x).1, (arcsin_mem_Icc x).2,
      (arcsin_mem_Icc y).1, (arcsin_mem_Icc y).2]
  have hs : |sin a| = sin |a| := by
    have hp : 0 ≤ sin |a| := sin_nonneg_of_mem_Icc ⟨abs_nonneg _, by linarith [pi_pos]⟩
    rcases le_total 0 a with h0 | h0
    · rw [abs_of_nonneg h0] at hp ⊢
      rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos h0, sin_neg] at hp ⊢
      rw [abs_of_nonpos (neg_nonneg.mp hp)]
  have hd : |x - y| / 2 ≤ sin |a| := by
    rw [h, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← hs]
    linarith [mul_le_of_le_one_right (abs_nonneg (sin a)) (abs_cos_le_one b)]
  have h' := arcsin_le_arcsin hd
  rw [arcsin_sin (by linarith [pi_pos, abs_nonneg a]) ha] at h'
  simpa only [a, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h'

end Distinctions.Physics
