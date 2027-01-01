module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Distinctions.Reverse

noncomputable def arc (e w b t : ℝ) : ℝ := e + w*t + b*t^2/2

theorem action (e w b s t : ℝ) :
    arc (arc e w b s) (w+b*s) b t = arc e w b (s+t) := by
  unfold arc
  ring

theorem ray (e w b : ℝ) (h : 0 ≤ b) :
    (∀ t : ℝ, 0 ≤ t → e ≤ arc e w b t) ∨
    (∀ t : ℝ, 0 ≤ t → e ≤ arc e w b (-t)) := by
  rcases le_total 0 w with h'|h'
  · left
    intro t ht
    unfold arc
    linarith [mul_nonneg h' ht, mul_nonneg h (sq_nonneg t)]
  · right
    intro t ht
    unfold arc
    linarith [mul_nonpos_of_nonpos_of_nonneg h' ht, mul_nonneg h (sq_nonneg t)]

theorem cross (e a b r s u w t l : ℝ) :
    arc (arc e a r t) (b+u*t) s l - arc (arc e b s l) (a+w*l) r t =
      (u-w)*t*l := by
  unfold arc
  ring

theorem sign (chi d : ℝ) (hd : 0 < d) (h : -4*chi*d < 0) : 0 < chi := by
  by_contra h'
  have h0 : 0 ≤ -4*chi := by linarith
  exact (not_le.mpr h) (mul_nonneg h0 hd.le)

theorem measure (M C chi g : ℝ) (hm : 0 < M) (hc : 0 < C) (hg : g ≠ 0)
    (h : M*(-4*chi*g) + C*g = 0) : 0 < chi ∧ 4*chi*M=C := by
  have hz : (4*chi*M-C)*g = 0 := by linear_combination -h
  have he := (mul_eq_zero.mp hz).resolve_right hg
  refine ⟨?_,by linarith⟩
  by_contra hn
  have h0 : chi ≤ 0 := by linarith
  linarith [mul_nonpos_of_nonpos_of_nonneg h0 hm.le]

theorem resonance (Z m c a b w : ℝ) (h : -Z*b + c*w = c*w - m*a) :
    Z*b = m*a := by linarith

theorem calibration (Z m a chi : ℝ) (h : Z*(4*chi*m*a)=m*a)
    (nz : m*a ≠ 0) : 4*chi*Z=1 := by
  have h0 : (4*chi*Z-1)*(m*a) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right nz)

theorem echo (e E0 E1 E0' E1' E0'' : ℝ) :
    e + (E1'-E1) + (E0''-E0') - (E0''-E0) = e + ((E1'-E0')-(E1-E0)) := by ring

theorem virial (P delta chi D L B : ℝ) (d : 0 < D) (l : L*B ≤ 0)
    (eq : P-delta=chi*D+L*B) (tr : delta < P) : 0 < chi := by
  by_contra h
  have hn : chi ≤ 0 := by linarith
  linarith [mul_nonpos_of_nonpos_of_nonneg hn d.le]

theorem shape (v e g chi t : ℝ) :
    (v-chi*g*t)^2 + 2*chi*arc e (v*g) (-chi*g^2) t = v^2+2*chi*e := by
  unfold arc
  ring

end Distinctions.Reverse
