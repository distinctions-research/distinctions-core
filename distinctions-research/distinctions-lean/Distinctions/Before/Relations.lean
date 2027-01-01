module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace Distinctions.Before
noncomputable section
def reward (w : ℝ) := w^2/2-w^3/3
def fluct (w : ℝ) := w*(1-w)
theorem switch_identity (a b : ℝ) :
    reward a + reward b = reward (a+b) + a*b*(a+b-1) := by
  unfold reward
  ring
theorem split_identity (a b : ℝ) :
    2*reward ((a+b)/2) - (reward a + reward b) =
      (a+b-1)*(a-b)^2/4 := by
  unfold reward
  ring
theorem resource_gap (a : ℝ) :
    3*a/16-reward a=a*(a-3/4)^2/3 := by
  unfold reward
  ring
theorem gain (x y : ℝ) :
    fluct x-fluct y = (x-y)*(1-x-y) := by
  unfold fluct
  ring
theorem step (x y : ℝ) :
    reward y-reward x = fluct x * (y-x) +
      (y-x)^2 * ((1-2*x)/2 - (y-x)/3) := by
  unfold reward fluct
  ring
theorem seven (d m : ℕ) (h : d ≥ 3) (h' : 2*d+1 ≤ m) : 7 ≤ m := by omega
theorem narrow (d m : ℕ) (h : 3 ≤ d) (h' : 2*d+1 ≤ m) (h'' : m ≤ 8) :
    d = 3 ∧ (m = 7 ∨ m = 8) := by omega

theorem calibrate (w r s f g : ℝ) :
   w*(r*(r*f-s*g)-r*f*(r-s))=w*r*s*(f-g) := by ring
theorem edge_form (x y a b : ℝ) :
    (x*a-y*b)^2 - (x-y)*(x*a^2-y*b^2) = x*y*(a-b)^2 := by ring
theorem cube_volume (a r : ℝ) (h : a = r^2) : a^3 = r^6 := by rw [h]; ring
theorem closed_source (s t m l k r : ℝ)
    (h : s + l*r^6 = k*m + t) : l*r^6 = k*m + t-s := by linarith
theorem clock_coefficient (s t m l n u v w : ℝ)
    (h : s+l=m+t)
    (dh : u+w+5*l*n = -m*n-7*t*n)
    (gr : v=u-n*s) :
    v + (4*l+2*m+8*t)*n = -w := by
  linear_combination gr + dh - n*h
theorem lapse_balance (k K z a m n q v : ℝ)
    (hl : v + (4*(K^2/12) + 2*k*m + 8*(a/8))*n = -q)
    (hz : z = -q) :
    v + (K^2/3 + 2*k*m + a)*n = z := by linarith
end
end Distinctions.Before
