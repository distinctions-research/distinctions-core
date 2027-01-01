module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- Scalar steps in the observer calculations. No physics axiomatized. -/
namespace Distinctions.Observer.Residues

theorem shearA (a b c x y z : ℝ) :
    a*(b*z-c*y)+b*(c*x-a*z)+c*(a*y-b*x) = 0 := by ring

theorem shearB (a b c x y z : ℝ) :
    x*(b*z-c*y)+y*(c*x-a*z)+z*(a*y-b*x) = 0 := by ring

theorem traceAxis (q : ℝ) :
    (1-9*q/25)-(1-q) = 16*q/25 := by ring

theorem massiveAxis (U Z : ℝ) :
    U^2/2 + Z^2 - (U-Z)^2/3 = (U+2*Z)^2/6 := by ring

theorem strictMass (U Z : ℝ) (u : 0 < U) (z : 0 ≤ Z) :
    0 < U^2/2 + Z^2 - (U-Z)^2/3 := by
  rw [massiveAxis]
  have h : 0 < U + 2 * Z := by linarith
  exact div_pos (pow_pos h _) (by norm_num)

theorem noHidden (a b s t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < s) (ht : 0 < t) (e : a*s+b*t = 0) : a = 0 ∧ b = 0 := by
  have ha' := mul_nonneg ha hs.le
  have hb' := mul_nonneg hb ht.le
  exact ⟨(mul_eq_zero.mp (show a*s = 0 by linarith)).resolve_right hs.ne',
    (mul_eq_zero.mp (show b*t = 0 by linarith)).resolve_right ht.ne'⟩

theorem ricciGap (a b c : ℝ) :
    (a^2-(b-c)^2)/2-(b^2-(c-a)^2)/2 = (a-b)*(a+b-c) := by ring

theorem round (a b c k u v : ℝ) (hb : 0 < b) (hab : b ≤ a) (hac : c ≤ a)
    (hk : 0 < k) (hv : u ≤ v)
    (field : u-v = k*((a^2-(b-c)^2)/2-(b^2-(c-a)^2)/2)) : a = b := by
  rw [ricciGap] at field
  by_contra h
  have h1 : 0 < a-b := sub_pos.mpr (lt_of_le_of_ne hab (Ne.symm h))
  have h2 : 0 < a+b-c := by linarith
  linarith [mul_pos hk (mul_pos h1 h2)]

theorem radiusBalance (r p k a b : ℝ) (h1 : r = 3*a*k+b)
    (h2 : p = -a*k-b) : r+p = 2*a*k ∧ 2*b = -(r+3*p) := by
  constructor <;> linarith

theorem radiationBarrier (K u : ℝ) :
    K*(1+u^2)/2 - K*u = K*(1-u)^2/2 := by ring

theorem noTurn (H V E : ℝ) (hv : 0 ≤ V) (he : 0 < E)
    (h : H^2 = V+E/3) : H ≠ 0 := by
  intro f
  rw [f] at h
  norm_num at h
  linarith

theorem shapeCost (d u w g : ℝ) (hd : 0 ≤ d) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (lo : -5*w ≤ g) (hi : g ≤ -3*w) :
    -6*(d/2+u+w) ≤ -3*d-2*u+g ∧ -3*d-2*u+g ≤ -2*(d/2+u+w) := by
  constructor <;> linarith

end Distinctions.Observer.Residues

