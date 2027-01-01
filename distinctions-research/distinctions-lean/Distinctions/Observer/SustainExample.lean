module

public import Distinctions.Observer.SustainTail
public import Distinctions.Observer.SustainCoverage

@[expose] public section

/-!
# A finite risk budget for 1,024 sites

Bound the three powers by repeated squaring. Each product is rounded
up to the next multiple of 10⁻³⁰. The kernel checks the small integer
calculations and the inequality at every rounding operation.
-/

noncomputable section
namespace Distinctions.Observer.Recruit

namespace Rounding

def grid : ℕ := 10^30
def value (x : ℕ) : ℝ := x / (grid : ℝ)
def product (x y : ℕ) : ℕ := x * y / grid + 1

theorem positive : (0 : ℝ) < grid := by norm_num [grid]

theorem upper (x y : ℕ) : value x * value y ≤ value (product x y) := by
  have h : x*y ≤ product x y * grid := by
    rw [product, Nat.add_mul, one_mul]
    exact (Nat.lt_div_mul_add (by decide : 0 < grid)).le
  have hp := positive
  rw [value, value, value, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hp hp) hp, ← mul_assoc (product x y : ℝ) (grid : ℝ) (grid : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hp.le

/-- k is the number of available binary digits in n. -/
def bound (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => grid
  | k+1, n =>
    let h := bound a k (n/2)
    let s := product h h
    if n%2 = 0 then s else product s a

theorem power {x : ℝ} {a : ℕ} (hx : 0 ≤ x) (start : x ≤ value a)
    (k n : ℕ) (digits : n < 2^k) : x^n ≤ value (bound a k n) := by
  induction k generalizing n with
  | zero =>
    have z : n = 0 := by rw [pow_zero] at digits; omega
    rw [z, pow_zero, bound, value, div_self positive.ne']
  | succ k ih =>
    rw [pow_succ] at digits
    have prev := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr digits)
    let h := bound a k (n/2)
    have sq : x^(n/2*2) ≤ value (product h h) := by
      rw [pow_mul, pow_two]
      exact (mul_self_le_mul_self (pow_nonneg hx _) prev).trans (upper h h)
    rw [bound]
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · simp only [even, if_true]
      simpa only [show n/2*2 = n by omega] using sq
    · simp only [odd, Nat.one_ne_zero, if_false]
      have t := (mul_le_mul sq start hx (by unfold value; positivity)).trans
        (upper (product h h) a)
      rw [← pow_succ, show n/2*2+1 = n by omega] at t
      exact t

theorem certify {x : ℝ} {n b : ℕ} (a k : ℕ) (hx : 0 ≤ x) (start : x ≤ value a)
    (digits : n < 2^k) (check : bound a k n = b) : x^n ≤ value b := by
  rw [← check]
  exact power hx start k n digits

end Rounding

open Rounding

theorem example_risk :
    (1 + size 32/12)*discount (size 32)^8000000 +
      ((4294967296:ℝ)+1)*leak 32 1024 +
      (1024:ℝ)*Recruitment.retention 1024 ^ 200000 < (24:ℝ)/10000000000 := by
  have launch : discount (size 32)^8000000 ≤ value 24951186169963983521 :=
    certify 999996948242187500000000000001 23
      (by norm_num [discount, size]) (by norm_num [discount, size, value, grid])
      (by decide) (by decide)
  have cash : cashRisk 1024 ≤ value 200520027 := by
    rw [cashRisk, zpow_neg, show (1024 : ℤ) = ↑(1024 : ℕ) by rfl, zpow_natCast, ← inv_pow]
    exact certify 952380952380952380952380952381 11
      (by norm_num) (by norm_num [value, grid]) (by decide) (by decide)
  have turnover : Recruitment.retention 1024 ^ 200000 ≤ value 7272089605397883 :=
    certify 999837239583333333333333333334 18
      (by norm_num [Recruitment.retention])
      (by norm_num [Recruitment.retention, value, grid]) (by decide) (by decide)
  rw [leak]
  refine lt_of_le_of_lt (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left launch (by norm_num [size]))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl cash) (by norm_num)))
    (mul_le_mul_of_nonneg_left turnover (by norm_num))) ?_
  norm_num [size, signRisk, value, grid]

end Distinctions.Observer.Recruit
