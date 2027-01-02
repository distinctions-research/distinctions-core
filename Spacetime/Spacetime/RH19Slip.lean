module

public import Std

@[expose] public section

/-! RH XIX. Scalar drift certificate for the autonomous role comparison rule.
    At equilibrium phase V scaled by 7 is 7 R + 6 e H, where R=d+L,
    H the high indicator. No kick preserves R. Spatial case analysis supplies
    the local hypotheses. The filtration and independence remain external. -/
namespace ReturnHome19.Slip
open Lean.Grind
set_option maxHeartbeats 1000000

section Drift
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing

/-- Twice the drift of 7V. The two shifted R increments add to a,
    their resulting H values add to b. -/
def drift (e h h0 a b : K) :=
  7*e*a+6*e*(2*(1-e)*h0+e*b-2*h)

theorem high (e a b : K) (he : 0 ≤ e) (hhalf : 2*e ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) :
    drift e 1 0 a b ≤ -2*e := by
  have u := mul_nonneg he (show 0 ≤ 1-a by grind)
  have v := mul_nonneg he (show 0 ≤ 1-b by grind)
  have t := mul_nonneg he (show 0 ≤ 1-2*e*b by grind)
  unfold drift
  grind

theorem highPeak (e a b : K) (he : 0 ≤ e) (hhalf : 2*e ≤ 1)
    (ha : a ≤ 0) (hb : b ≤ 2) :
    drift e 1 0 a b ≤ -2*e := by
  have u := mul_nonneg he (show 0 ≤ -a by grind)
  have v := mul_nonneg he (show 0 ≤ 2-b by grind)
  have t := mul_nonneg he (show 0 ≤ 1-e*b by grind)
  unfold drift
  grind

theorem low (e h0 a b : K) (he : 0 ≤ e) (hhalf : 2*e ≤ 1)
    (hh : h0 ≤ 1) (ha : a ≤ -2) (hb : b ≤ 2) :
    drift e 0 h0 a b ≤ -2*e := by
  have u := mul_nonneg he (show 0 ≤ -2-a by grind)
  have v := mul_nonneg he (show 0 ≤ 2-b by grind)
  have w := mul_nonneg (show 0 ≤ 1-e by grind) (show 0 ≤ 1-h0 by grind)
  have t := mul_nonneg he (show 0 ≤ 2-2*(1-e)*h0-e*b by grind)
  unfold drift
  grind

theorem originFree (e a b : K) (he : 0 ≤ e) (hhalf : 2*e ≤ 1)
    (ha : a ≤ 4) (hb : b ≤ 2) :
    drift e 0 0 a b ≤ 34*e := by
  have u := mul_nonneg he (show 0 ≤ 4-a by grind)
  have v := mul_nonneg he (show 0 ≤ 2-b by grind)
  have w := mul_nonneg he (show 0 ≤ 1-e*b by grind)
  unfold drift
  grind

theorem originPaired (e a b : K) (he : 0 ≤ e) (_hhalf : 2*e ≤ 1)
    (ha : a ≤ 0) (hb : b ≤ 2) :
    drift e 0 1 a b ≤ 34*e := by
  have u := mul_nonneg he (show 0 ≤ -a by grind)
  have v := mul_nonneg he (show 0 ≤ 2-b by grind)
  have w := mul_nonneg he (show 0 ≤ 2-2*(1-e)-e*b by grind)
  unfold drift
  grind

theorem horizon (e : K) (he : 0 < e) (v p c : Nat → K) (hc : c 0 = 0) (hcstep : ∀ n, c (n+1) = c n + 1)
    (hz : v 0 = 0) (hp : p 0 = 0)
    (hn : ∀ n, 0 ≤ v n)
    (hd : ∀ n, v (n+1) - v n ≤ e*(18*(p (n+1) - p n)-1)) (n : Nat) :
    c n ≤ 18 * p n := by
  have main : ∀ j : Nat, v j ≤ e * (18 * p j - c j) := by
    intro j
    induction j with
    | zero => rw [hz,hp,hc]; grind
    | succ j ih => have := hd j; rw [hcstep]; grind
  have := main n
  have := hn n
  by_cases h : c n ≤ 18 * p n
  · exact h
  · have := mul_pos he (show 0 < c n-18*p n by grind)
    grind
end Drift

def cmp (a b : Bool) := (a ^^ b,a)
def recover (u v : Bool) := (v,u ^^ v)
theorem jobs (a b : Bool) : recover (cmp a b).1 (cmp a b).2 = (a,b) := by
  cases a <;> cases b <;> decide
theorem route (x a b : Bool) : (x ^^ (cmp a b).1) ^^ (cmp a b).1 = x := by
  cases a <;> cases b <;> cases x <;> decide

theorem capacity (d h d' h' n : Nat) (hn : d+h ≤ n)
    (hi : d'+h' ≤ d+h+1) : d'+h' ≤ n+1 := by omega

#print axioms high
#print axioms highPeak
#print axioms low
#print axioms originFree
#print axioms originPaired
#print axioms horizon
#print axioms jobs
#print axioms route
#print axioms capacity
end ReturnHome19.Slip
