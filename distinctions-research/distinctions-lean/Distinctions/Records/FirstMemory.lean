module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic

@[expose] public section

/-! Algebra of the jump law and comparison window.
Scaling limits and realization are paper proofs. -/
namespace Distinctions.FirstMemory
noncomputable section
def up (x a b c : ℝ) := (1-x)*(a*(1-x)^2+2*b*x*(1-x)+c*x^2)
theorem drift_eq (m a b c : ℝ) :
    2*(up ((1+m)/2) a b c - up ((1-m)/2) a b c)
    = (c-3*a-2*b)*m/2-(a+c-2*b)*m^3/2 := by
  unfold up
  ring

def A (p r s h : ℝ) := ((4*p-3)*r-(4*p-1)*h-2*s)/2
def K (p r s h : ℝ) := (2*(r-h)-(2*p-1)*(r+h-2*s))/4
theorem gain (p r s h : ℝ) :
    A p r s h = ((p*r+(1-p)*h)-3*((1-p)*r+p*h)-2*s)/2 := by
  unfold A
  ring
theorem current (p r s h u : ℝ) :
    (1+3*u)/4*(p*h-(1-p)*r)+(1-u)/4*(p*r-(1-p)*h)
     +(1-u)/2*(2*p-1)*s =
    (2*p-1)*(r+h+2*s)/4-K p r s h*u := by
  unfold K
  ring
theorem order_saves (p r s h v : ℝ)
    (hv : v*(r+h-2*s)=2*A p r s h) :
    4*(2*p-1)*K p r s h = (1+v-(2*p-1)^2)*(r+h-2*s)+4*s := by
  unfold A at hv
  unfold K
  linarith only [hv]
theorem reserve_floor (p r s h v : ℝ)
    (hv : v*(r+h-2*s)=2*A p r s h) (hs : 0 ≤ s) :
    (1+v-(2*p-1)^2)*(r+h-2*s) ≤ 4*(2*p-1)*K p r s h := by
  rw [order_saves p r s h v hv]
  linarith

theorem ordered_current (p r s h v : ℝ)
    (hv : v*(r+h-2*s)=2*A p r s h) :
    4*(2*p-1)*((2*p-1)*(r+h+2*s)/4-K p r s h*v) =
      ((2*p-1)^2-v)*((1+v)*(r+h-2*s)+4*s) := by
  have h1 := order_saves p r s h v hv
  linarith only [congrArg (fun x : ℝ => v*x) h1]

def discriminates (B q t : ℝ) : Prop := min B (B-1+q*t) < min (2*t) 1
theorem window (B q t : ℝ) (hb : 1 < B) :
    discriminates B q t ↔ B-1 < (2-q)*t ∧ q*t < 2-B := by
  unfold discriminates
  have h1 : ¬B < min (2*t) 1 := by
    intro h
    exact (not_lt_of_ge hb.le) (lt_of_lt_of_le h (min_le_right _ _))
  rw [min_lt_iff, or_iff_right h1, lt_min_iff]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem optimal_wait (B q : ℝ) (hb : 1 < B) (hq : 0 < q) :
    (∃ t : ℝ, 0 < t ∧ discriminates B q t) ↔ B < 2-q/2 := by
  constructor
  · rintro ⟨t, ht, H⟩
    obtain ⟨h,k⟩ := (window B q t hb).mp H
    by_cases cmp : 1/2 ≤ t
    · nlinarith [mul_le_mul_of_nonneg_left cmp hq.le]
    · have hq2 : 0 < 2-q := by
        by_contra! e
        linarith [mul_nonpos_of_nonpos_of_nonneg e ht.le]
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge cmp) hq2.le]
  · intro H
    exact ⟨1/2, by norm_num, (window B q _ hb).mpr (by constructor <;> linarith)⟩

/-- Strict lower bound on the normalized reserve. Here g is early net draw,
j is the reduction in power from ordering and c is the rate ratio.
The comparison condition is written without division. -/
theorem price (B g j c : ℝ) (hb : 1 < B) (hg : 0 < g) (hc : 0 < c)
    (window_exists : (B-1)*c < c-(j-g)/g) :
    j < (1+c)*(B*g) := by
  have h := mul_pos (sub_pos.mpr hb) hc
  have hw : (j-g)/g < c := by linarith
  have h2 := (div_lt_iff₀ hg).mp hw
  have h3 := mul_pos (mul_pos (sub_pos.mpr hb) hg) (show 0 < 1+c by linarith)
  linarith

end
end Distinctions.FirstMemory
