module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Distinctions.Gravity.Price
/-! Exact consequences after the port norm has been specified. -/
def bill (r c x y : ℝ) := (c*x)^2 + y^2 - 2*r*(c*x)*y
theorem contrast (r c x y : ℝ) :
    bill (-r) c x y - bill r c x y = 4*r*(c*x)*y := by unfold bill; ring

theorem recover {r c d : ℝ} (hr : r ≠ 0)
    (he : bill (-r) c 1 1 - bill r c 1 1 = bill (-r) d 1 1 - bill r d 1 1) :
    c = d := by
  rw [contrast, contrast] at he
  have h : r * (c - d) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr)

def nextValue (c r x y : ℝ) := (1+r)*c*y-r*x
def quad (c x y : ℝ) := x^2+y^2-2*c*x*y
theorem decrease (c r x y : ℝ) :
    quad c x y - quad c y (nextValue c r x y) = (1-r^2)*(x-c*y)^2 := by
  unfold quad nextValue
  ring

theorem wronskian (c r x y u v : ℝ) :
    nextValue c r x y*v - y*nextValue c r u v = r*(y*u-x*v) := by
  unfold nextValue
  ring

theorem read_velocity (x c a v : ℝ) :
    (c*x+a*v)*1-x*c = a*v := by ring

theorem transfer_contrast (p q w r : ℝ) :
    ((p^2 + q^2) + 2*r*p*q + w) - ((p^2 + q^2) - 2*r*p*q + w) =
      4*r*p*q := by ring
end Distinctions.Gravity.Price
