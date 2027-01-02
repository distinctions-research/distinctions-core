module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- D25. Complex states are viewed as real vectors.
   The surviving binary reflection has been absorbed into v and y. -/
namespace Drift
noncomputable section
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem residual_sq (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (c : ℝ) (hc : ⟪u,v⟫ = c) : ‖v - c • u‖ ^ 2 = 1 - c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hc2 : ⟪v,u⟫ = c := by rw [real_inner_comm, hc]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, hv, hc2, hc, real_inner_self_eq_norm_sq, hu]
  ring

theorem centered (u v x : H) (hu : ‖u‖ = 1)
    (c a : ℝ) (hc : ⟪u,v⟫ = c) (hx : ⟪x,u⟫ = a) :
    ⟪x - a • u, v - c • u⟫ = ⟪x,v⟫ - a*c := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hc, hx]
  ring

theorem recoil (u v x y : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (he : ⟪x,v⟫ = ⟪y,u⟫) (a b c : ℝ)
    (ha : ⟪x,u⟫ = a) (hb : ⟪y,v⟫ = b) (hc : ⟪u,v⟫ = c) :
    ((a-b)*c)^2 ≤ (‖x-a • u‖+‖y-b • v‖)^2 * (1-c^2) := by
  have hcv : ⟪v,u⟫ = c := by rw [real_inner_comm, hc]
  have hz : ‖u-c • v‖ = ‖v-c • u‖ := by
    have hi := residual_sq u v hu hv c hc
    have hj := residual_sq v u hv hu c hcv
    nlinarith [norm_nonneg (u-c • v), norm_nonneg (v-c • u)]
  have hr := abs_real_inner_le_norm (x-a • u) (v-c • u)
  have hs := abs_real_inner_le_norm (y-b • v) (u-c • v)
  rw [centered u v x hu c a hc ha] at hr
  rw [centered v u y hv c b hcv hb, hz, ← he] at hs
  have h : |(a-b)*c| ≤ (‖x-a • u‖+‖y-b • v‖)*‖v-c • u‖ := by
    rw [show (a-b)*c = (⟪x,v⟫ - b*c) - (⟪x,v⟫ - a*c) by ring]
    rw [add_mul, add_comm]
    exact le_trans (abs_sub _ _) (add_le_add hs hr)
  have hj := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow (‖x-a • u‖+‖y-b • v‖), residual_sq u v hu hv c hc] at hj

theorem contrast (d c s : ℝ) (h : (d*c)^2 ≤ s^2*(1-c^2)) :
    c^2*(d^2+s^2) ≤ s^2 := by nlinarith

theorem binary_tight (c d : ℝ) (h : c^2+d^2=1) :
    ((d-(-d))*c)^2 = (c+c)^2*(1-c^2) := by
  rw [show 1-c^2=d^2 by linarith]
  ring

theorem hot_split (a b r : ℝ) (h : a^2+b^2=1) :
    (1-r^2)*(1-a^2-b^2*r^2) = b^2*(1-r^2)^2 := by
  rw [show 1-a^2=b^2 by linarith]
  ring

theorem return_excess (p : Fin 6 → ℝ) (s : ∑ i, p i = 1) :
    ∑ i, (p i-1/6)^2 = (∑ i, (p i)^2)-1/6 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem cone_square (a m x p : ℝ) (h : p^2=2*m*x+a*x^2) :
    (m+a*x)^2=m^2+a*p^2 := by rw [h]; ring
end
end Drift
#print axioms Drift.recoil
#print axioms Drift.return_excess
#print axioms Drift.cone_square
