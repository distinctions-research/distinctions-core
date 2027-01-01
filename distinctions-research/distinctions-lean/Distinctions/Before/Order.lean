module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Distinctions.Before

/-! Local order conditions after integrating by parts, at one metric jet.
Output r denotes derivative with respect to scalar curvature. -/
theorem zeroMomentum (r dW W dr y z b : ℝ)
    (zero : r*dW - W*dr + b*y*z = 0) :
    r*dW - W*dr = -b*y*z := by linarith

theorem constantFactor (u r c : ℝ) (hu : u ≠ 0) (hr : r < 0)
    (law : r^2*u = c) (r' : ℝ) (hr' : r' < 0) (law' : r'^2*u=c) :
    r = r' := by
  have h : (r-r')*(r+r')*u=0 := by
    linear_combination law - law'
  have t := (mul_eq_zero.mp h).resolve_right hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (by linarith))

theorem trace_inverse (p k coeff : ℝ)
    (law : k - 3*k = 2*coeff*p) : k = -coeff*p := by linarith
theorem kinetic (x k p y z w : ℝ)
    (tr : k = -z*p) (law : x - y*k = 2*z*w) :
    x = 2*z*w-z*y*p := by rw [tr] at law; linarith
theorem combine (dG dR y z B : ℝ)
    (hG : dG = -2*B*dR) :
    dG + B*y*z = B*(-2*dR+y*z) := by rw [hG];ring

theorem scalar_char (u v c a b d : ℝ)
    (pde : 2*u*v=c*d) (dpde : 2*a*v+2*u*b=c) :
    2*u*(b*u + v*a) = c*u ∧ u*v=c*d/2 := by
  constructor
  · have h : 2*(b*u+v*a)=c := by linarith
    linear_combination u*h
  · linarith

theorem characteristic_invariant (s y u c dy du : ℝ)
    (p1 : 2*s*u*dy=c*y) (p2 : 2*s*du=c) :
    2*s*(u*dy-y*du)=0 := by linear_combination p1-y*p2

theorem shell (u v c y : ℝ) (hu : u ≠ 0) (h : 2*u*v=c*y) :
    v=c*y/(2*u) := by
  field_simp
  linarith

theorem conformal_quadratic (a x r m H S p y : ℝ)
    (data : a + x - m - H = 0) (load : y=8*m) (shear : S=8*H)
    (curvature : r=8*a) (trace : p=8*x) :
    r+p-S=y := by linarith
end Distinctions.Before

namespace Distinctions.Before

theorem gradient_mixing (a b c d e f : ℝ)
    (ab : a = b) (bc : b = -c) (cd : c = d)
    (de : d = -e) (ef : e = f) (fa : f = -a) : a = 0 := by
  linarith

theorem pure_trace_ripple (R y gp k : ℝ) (hy : y ≠ 0)
    (canonical : R = gp * y) (scale : R = 8*k*y) : gp = 8*k := by
  exact mul_right_cancel₀ hy (canonical.symm.trans scale)

theorem ripple_survives (k2 l f : ℝ) (hk : 0 < k2) (hl : 0 < l)
    (hf : f ≠ 0) : k2 / (k2 + 6*l) * f ≠ 0 :=
  mul_ne_zero (div_ne_zero (by linarith) (by linarith)) hf

theorem scale_rate (R y A K2 l Lam : ℝ)
    (compare : R = A*y - 8*l)
    (canonical : R = -(2/3)*K2 + A*y + 2*Lam) : K2 = 12*l+3*Lam := by
  linarith

theorem relative_rate (K b l Lam c : ℝ)
    (motion : b = -c*K/6) (data : K^2 = 12*l+3*Lam) :
    b^2 = c^2 * (l/3+Lam/12) := by
  rw [motion]
  linear_combination c^2/36 * data

theorem price_curvature (k R H : ℝ) (hk : k ≠ 0) (h : H = -2*k*R) :
    R/2 = -H/(4*k) := by
  rw [h];field_simp;ring

end Distinctions.Before
