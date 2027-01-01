module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Local temporal order, exact work increments on a tilted front, and a
    scalar dispersion inequality. These lemmas cover algebraic parts of
    Theorems 1–3 of When_slices_exist.md. They make no analytic estimates. -/
namespace Distinctions.Gravity.Front

def grade (q s t : ℤ) := q * t + s

theorem band_reads {q s r h : ℤ} (t : ℤ)
    (lo : -(q - 1) ≤ q * h + r - s) (hi : q * h + r - s ≤ q - 1) :
    grade q r (t+h) < grade q s (t+1) ∧ grade q s t < grade q r (t+h+1) := by
  unfold grade
  constructor <;> linarith

theorem band_height {q s r h t u n : ℤ}
    (hq : 0 < q) (lo : 0 ≤ q*h + r - s) (hi : q*h + r - s < q)
    (a : grade q s t ≤ n) (b : n < grade q s (t+1))
    (c : grade q r u ≤ n) (d : n < grade q r (u+1)) :
    0 ≤ h+t-u ∧ h+t-u ≤ 1 := by
  unfold grade at *
  constructor
  · by_contra h0
    have he : h+t-u ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left he hq.le
    linarith
  · by_contra h1
    have he : 2 ≤ h+t-u := by omega
    have hm := mul_le_mul_of_nonneg_left he hq.le
    linarith

def same (a b d e : ℝ) := (d-a)*(e-b)
def stagger (a b d e : ℝ) := (d-b)*(e-a)

theorem energy_zero (a b d e : ℝ) :
    ((d+e)/2-(a+b)/2)^2-((b-a)-(e-d))^2/4 = same a b d e := by
  unfold same
  ring

theorem energy_one (a b d e : ℝ) :
    ((d+e)/2-(a+b)/2)^2-((b-a)+(e-d))^2/4 = stagger a b d e := by
  unfold stagger
  ring

theorem outgoing (a b c d e : ℝ) :
    stagger b c d e - same a b d e = (c-a)*(b-e) := by
  unfold stagger same
  ring

theorem incoming (a b c d e : ℝ) :
    same d e b c - stagger d e a b = (c-a)*(b-d) := by
  unfold stagger same
  ring

theorem tied (a b c d e f : ℝ) :
    same b c e f - same a b d e = (c-a)*(b-e)+(f-d)*(e-b) := by
  unfold same
  ring

theorem track (a b c g h : ℝ) :
    (c-a)*(h*(c-b)-g*(b-a)) =
      h*(c-b)^2-g*(b-a)^2+(h-g)*(c-b)*(b-a) := by ring

theorem pow_bounds (n : ℕ) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ x^n ∧ x^n ≤ 1 ∧
    ((n:ℝ)+1)*x^n*(1-x) ≤ 1 - x^(n+1) := by
  induction n with
  | zero => simp [sub_nonneg.mpr hu]
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := ih
    have hd : x^(n+1) ≤ x^n := by
      rw [pow_succ]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hu)]
    have he : 0 ≤ x^(n+1) := by rw [pow_succ]; exact mul_nonneg ha hx
    refine ⟨he, le_trans hd hb, ?_⟩
    have hn : 0 ≤ (n:ℝ)+1 := by
      have hh : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    have hf := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd hn) (sub_nonneg.mpr hu)
    rw [Nat.cast_succ, pow_succ x (n+1)]
    linarith

theorem radial_bound (p b x a : ℝ)
    (hp : 4 ≤ p) (hb : 0 ≤ b) (hc : b ≤ 13/100) (hd : p*b ≤ 13/25)
    (hx : 0 < x) (hu : x ≤ 1) (ha : 0 ≤ a) (hk : a ≤ 1)
    (hj : (p-1)*a*(1-x) ≤ 1) :
    (1+p*(b*x*a))^2*(1-x) < (1+b*x*a)*(1-x*(1+b*x*a)/2) := by
  have ht : (2*p-1)*a*(1-x) ≤ 3 := by
    have h0 := mul_nonneg (by linarith : 0 ≤ p-2) (mul_nonneg ha (sub_nonneg.mpr hu))
    linarith
  have h1 : (2*p-1)*b*a*(1-x) ≤ 39/100 := by
    linarith [mul_le_mul_of_nonneg_left ht hb]
  have h2 : (p*b*a)^2 ≤ (13/25:ℝ)^2 := by
    have h0 := mul_nonneg (by linarith : 0 ≤ p) hb
    have h3 := mul_le_mul_of_nonneg_left hk h0
    nlinarith [mul_nonneg h0 ha]
  have h3 : (p*b*a)^2*x*(1-x) ≤ (13/25:ℝ)^2/4 := by
    have h0 : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    linarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg (p*b*a))]
  have h4 : (b*x*a)^2 ≤ (13/100:ℝ)^2 := by
    have h0 := mul_nonneg hb hx.le
    have h5 := mul_le_mul_of_nonneg_left hk h0
    have h6 := mul_le_mul_of_nonneg_left hu hb
    nlinarith [mul_nonneg h0 ha]
  have h5 : 0 < 1/2 - (2*p-1)*b*a*(1-x)
      - (p*b*a)^2*x*(1-x) - (b*x*a)^2/2 := by linarith
  linarith [mul_pos hx h5]

theorem full_radial_bound (n : ℕ) (b x : ℝ)
    (hn : 2 ≤ (n:ℝ)) (hb : 0 ≤ b) (hc : b ≤ 13/100)
    (hd : ((n:ℝ)+2)*b ≤ 13/25) (hx : 0 < x) (hu : x ≤ 1) :
    let p := (n:ℝ)+2
    let r := b*x^(n+1)
    (1+p*r)^2*(1-x) < (1+r)*(1-x*(1+r)/2) := by
  obtain ⟨ha,hk,hj⟩ := pow_bounds n x hx.le hu
  have H := radial_bound ((n:ℝ)+2) b x (x^n) (by linarith) hb hc hd hx hu ha hk
    (by linarith [(pow_bounds (n+1) x hx.le hu).1])
  dsimp
  rw [pow_succ x n, mul_comm (x^n) x, ← mul_assoc b x (x^n)]
  exact H

theorem price_threshold (x b : ℝ) :
    (1+b*x)*(1-x*(1+b*x)/2) - (1+2*(b*x))^2*(1-x) =
      x*(1/2-3*b+(3*b-4*b^2)*x+7/2*b^2*x^2) := by ring

end Distinctions.Gravity.Front
