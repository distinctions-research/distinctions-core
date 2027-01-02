module

public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

/- D22. Bool is the sign bit. phase tracks an accumulated Z exponent mod 2. -/
namespace Turn22
structure Slot where
  s : Bool
  job : ℕ
  phase : Bool

def hit (a b : Slot) : Slot × Slot :=
  (⟨b.s, b.job, xor b.phase a.s⟩, ⟨a.s, a.job, xor a.phase b.s⟩)
theorem reverse (a b : Slot) : hit (hit a b).1 (hit a b).2 = (a,b) := by
  cases a with
  | mk s i f =>
    cases b with
    | mk t j g => cases s <;> cases t <;> cases f <;> cases g <;> rfl

noncomputable def p (t : ℝ) (a b : Slot) := if a.s = b.s then (1+t)/2 else (1-t)/2
theorem equalRate (t : ℝ) (a b : Slot) :
    p t (hit a b).1 (hit a b).2 = p t a b := by
  simp [p,hit,eq_comm]
theorem total (t : ℝ) (a b : Slot) :
    1 - p t a b + p t (hit a b).1 (hit a b).2 = 1 := by
  rw [equalRate];ring

-- Each pair (c,d) represents c+d*x. Multiplication is modulo x^2=1.
abbrev Pair := ℝ × ℝ
def times (a b : Pair) : Pair := (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1)
def val (x : ℝ) (a : Pair) := a.1 + a.2*x
theorem signedProduct (x : ℝ) (hx : x^2=1) (a b : Pair) :
    val x (times a b) = val x a * val x b := by
  unfold val times
  dsimp
  have : a.2*b.2*x^2 = a.2*b.2 := by rw [hx]; ring
  calc
    _ = a.1*b.1 + (a.1*b.2+a.2*b.1)*x + a.2*b.2*x^2 := by rw [this];ring
    _ = _ := by ring

-- t is mean sign under the tilted spin measure. z = g*j, E[z]=t^2.
-- After averaging over variables l and k, use 1+t*z and 1+r*t^2*z.
def live (t r : ℝ) := val (t^2) (times (1,t) (1,r*t^2))
-- In the signed expression E[g | z] is handled unnormalized:
-- E[g * (a+b*z)] = t*(a+b), since g*z=j.
def signal (t r : ℝ) :=
  let q := times (1,t) (t,r*t)
  t^2*(q.1+q.2)
def cut (t r : ℝ) := 1 + r*t^3
def base (t r : ℝ) := t^4 + r*t^3
def gain (t r : ℝ) := t^3*(1+r*t)

theorem rate (t r : ℝ) : live t r - cut t r = gain t r := by
  simp [live,cut,gain,val,times];ring
theorem signed (t r : ℝ) : signal t r - base t r = gain t r := by
  simp [signal,base,gain,times];ring
theorem conditional (t r : ℝ) :
    signal t r * cut t r - base t r * live t r = gain t r * (1-t^4) := by
  simp [signal,live,base,cut,times,val,gain];ring
theorem lag (t : ℝ) :
    2*(t+t^2) - (t*(1+t^2)+2*t^2) = t*(1-t^2) := by ring
theorem terminalLag (t : ℝ) :
    (t^4/32+17/64) - (t^5/64+t^4/64+17/64) = t^4*(1-t)/64 := by ring

#print axioms reverse
#print axioms equalRate
#print axioms total
#print axioms signedProduct
#print axioms rate
#print axioms signed
#print axioms conditional
#print axioms lag
#print axioms terminalLag
end Turn22
