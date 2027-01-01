module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two competing roots

To repair one of two candidate layouts the endpoint levels must be
opposite. Disjoint private views of equal law give at most one half.
The exact deficit identity also allows different response biases,
correlation and repair failures even on opposite endpoint levels.
-/

namespace Distinctions.Observer.WitnessFormation.Cones
open Finset

def value (b : Bool) : ℝ := if b then 1 else 0
def apart (a b : Bool) := value (a ^^ b)

theorem mismatch (a b : Bool) :
    apart a b = value a + value b - 2 * value a * value b := by
  cases a <;> cases b <;> norm_num [value, apart]

theorem split (p q both : ℝ) :
    2*(p+q-2*both) = 1 + (p-q)^2 - (p+q-1)^2 - 4*(both-p*q) := by ring

variable {Ω : Type} [Fintype Ω]

def mean (mass : Ω → ℝ) (X : Ω → Bool) := ∑ w, mass w * value (X w)
def opposing (mass : Ω → ℝ) (A B : Ω → Bool) := ∑ w, mass w * apart (A w) (B w)

/-- Equal bias forces a negative covariance to beat one half. -/
theorem budget (mass : Ω → ℝ) (A B : Ω → Bool) :
    let p := mean mass A
    let q := mean mass B
    let both := ∑ w, mass w * value (A w) * value (B w)
    2 * opposing mass A B = 1 + (p-q)^2 - (p+q-1)^2 - 4*(both-p*q) := by
  dsimp only
  rw [← split]
  congr 1
  unfold mean opposing
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [mismatch]; ring

variable {Λ : Type} [Fintype Λ]

theorem independent (m : Ω → ℝ) (v : Λ → ℝ)
    (M : ∑ x, m x = 1) (V : ∑ y, v y = 1) (A : Ω → Bool) (B : Λ → Bool) :
    ∑ x, ∑ y, m x * v y * apart (A x) (B y) =
    mean m A + mean v B - 2 * (mean m A) * (mean v B) := by
  unfold mean
  have e (x : Ω) (y : Λ) :
      m x * v y * apart (A x) (B y) =
      m x * value (A x) * v y + m x * (v y * value (B y)) -
        2 * (m x * value (A x)) * (v y * value (B y)) := by rw [mismatch]; ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, M, V, mul_one, one_mul]

/-- X and Y are the entire two endpoint views. Success may depend
on both views, but it requires opposite local decisions. -/
theorem two_cones (m : Ω → ℝ) (v : Λ → ℝ) (pos : ∀ x, 0 ≤ m x) (pos' : ∀ y, 0 ≤ v y)
    (M : ∑ x, m x = 1) (V : ∑ y, v y = 1) (A : Ω → Bool) (B : Λ → Bool)
    (same : mean m A = mean v B) (repair : Ω → Λ → Bool)
    (needs : ∀ x y, repair x y = true → A x ≠ B y) :
    (∑ x, ∑ y, m x * v y * value (repair x y)) ≤ 1/2 := by
  have dom (x : Ω) (y : Λ) : value (repair x y) ≤ apart (A x) (B y) := by
    have := needs x y
    cases a : A x <;> cases b : B y <;> cases c : repair x y <;>
      simp_all [value, apart]
  calc
    _ ≤ ∑ x, ∑ y, m x * v y * apart (A x) (B y) := by
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (dom x y) (mul_nonneg (pos x) (pos' y))
    _ ≤ _ := by
      rw [independent m v M V, same]
      linarith only [sq_nonneg (2*mean v B - 1)]

/-- One patch cannot influence both endpoints if twice the working
radius is smaller than their separation in the line coordinates. -/
theorem separated (x y r : ℤ) (gap : 2*r < y-x) :
    Disjoint {z : ℤ | x-r ≤ z ∧ z ≤ x+r} {z : ℤ | y-r ≤ z ∧ z ≤ y+r} := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  simp only [Set.mem_setOf_eq] at hx hy
  omega

end Distinctions.Observer.WitnessFormation.Cones
