module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/- Scalar and local transition lemmas. The graph, representation and probability
   reductions are explained in the manuscript and are not axiomatized here. -/
namespace Distinctions.Recursion.C13
def tick (r i : ℕ) : ℕ := if r=i then i+1 else if r=i+1 then i else r

theorem rewind (i r : ℕ) : tick (tick r i) i = r := by
  unfold tick
  split_ifs <;> omega

theorem stays_below {i j r : ℕ} (h : i ≠ j) (b : r ≤ j) : tick r i ≤ j := by
  unfold tick
  split_ifs <;> omega

theorem never_full {i r d : ℕ} (b : r ≤ i) (hi : i < d) : r ≠ d := by omega

theorem two_decoders {t g left right common : ℕ}
    (u : left ≤ t) (v : right ≤ t) (s : common ≤ left + right)
    (h : 2*t < g) : common < g := by omega

theorem parity_room (q : ℝ) :
    q*(q+1)/2 + q*(q-1)/2 = q*q := by ring

theorem scalar_impossible {n K h R : ℝ} (hk : K=1+2*n*h)
    (c : (1+2*(n-1)*h)*R=K*R) (hp : 0<h) : R=0 := by
  have e : h*R=0 := by
    rw [hk] at c
    linarith
  exact (mul_eq_zero.mp e).resolve_left (ne_of_gt hp)

theorem cold_start {A B w n : ℕ} (h : A^n ≤ w * B^n)
    (zero : B=0) (hn : 0<n) (ha : 0<A) : False := by
  rw [zero,zero_pow (ne_of_gt hn),mul_zero] at h
  exact (not_lt_of_ge h) (pow_pos ha n)

theorem variance_step (t u a : ℝ) :
    2*t*(a*(t-u)) - a*(t*t-u*u) = a*(t-u)^2 := by ring

theorem levels (p q x y : ℝ) :
    p^2*x^2 - q^2*y^2 =
      (p-q)*(p+q)*x^2 + q^2*(x^2-y^2) := by ring

theorem rate_slack {E δ l V : ℝ} (bound : E - δ*l ≤ 2*V)
    (small : 2*δ*l ≤ E) : E ≤ 4*V := by linarith

theorem cut_price {ε z i : ℝ} (k : 0 < i)
    (cap : 2*z*i ≤ 2*ε*i) : z ≤ ε := by
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) k]

theorem drift_guard {a b : ℝ} : 2*a*b ≤ a^2 + b^2 := by
  nlinarith [sq_nonneg (a-b)]

end Distinctions.Recursion.C13
#print axioms Distinctions.Recursion.C13.rewind
#print axioms Distinctions.Recursion.C13.stays_below
#print axioms Distinctions.Recursion.C13.never_full
#print axioms Distinctions.Recursion.C13.two_decoders
#print axioms Distinctions.Recursion.C13.parity_room
#print axioms Distinctions.Recursion.C13.scalar_impossible
#print axioms Distinctions.Recursion.C13.cold_start
#print axioms Distinctions.Recursion.C13.variance_step
#print axioms Distinctions.Recursion.C13.levels
#print axioms Distinctions.Recursion.C13.rate_slack
#print axioms Distinctions.Recursion.C13.cut_price
#print axioms Distinctions.Recursion.C13.drift_guard
