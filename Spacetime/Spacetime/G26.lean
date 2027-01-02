module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Scalar identities for Gravity XXVI. -/

namespace G26
open Finset

noncomputable def score (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => score u n / 2 + u ^ (n + 1) / 2

theorem start (u : ℝ) : score u 0 = 1 := rfl

theorem step (u : ℝ) (n : ℕ) :
    score u (n+1) = score u n / 2 + u ^ (n+1) / 2 := rfl

theorem unique (u : ℝ) (f : ℕ → ℝ) (h0 : f 0 = 1)
    (hs : ∀ n, f (n+1) = f n / 2 + u ^ (n+1) / 2) :
    ∀ n, f n = score u n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, step, ih]

theorem scaled (u : ℝ) (n : ℕ) :
    (2:ℝ)^n * score u n = 1 + (∑ r ∈ range n, (2*u)^(r+1))/2 := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [step, sum_range_succ]
    calc
      _ = (2:ℝ)^n * score u n + (2*u)^(n+1)/2 := by
        rw [mul_pow, pow_succ]
        ring
      _ = _ := by rw [ih]; ring

theorem finiteSum (u : ℝ) (n : ℕ) :
    score u n = (1 + (∑ r ∈ range n, (2*u)^(r+1))/2)/2^n := by
  apply (eq_div_iff (pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0))).2
  rw [mul_comm]
  exact scaled u n

theorem resonant (n : ℕ) :
    score (1/2) n = (1 + (n:ℝ)/2)/2^n := by
  rw [finiteSum, show (2:ℝ)*(1/2) = 1 by norm_num]
  simp

theorem geometric (u : ℝ) (n : ℕ) :
    (1-2*u)*(2:ℝ)^n * score u n = 1-u-u*(2*u)^n := by
  induction n with
  | zero => simp [score]; ring
  | succ n ih =>
    rw [step, pow_succ, pow_succ u, pow_succ (2*u)]
    calc
      _ = (1-2*u)*(2:ℝ)^n * score u n + (1-2*u)*u*(2*u)^n := by
        rw [mul_pow]; ring
      _ = _ := by rw [ih]; ring

theorem offResonance {u : ℝ} (hu : 1-2*u ≠ 0) (n : ℕ) :
    score u n = (1-u-u*(2*u)^n)/((1-2*u)*2^n) := by
  apply (eq_div_iff (mul_ne_zero hu (pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0)))).2
  rw [mul_comm]
  exact geometric u n

theorem intact (n : ℕ) : score 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, ih, one_pow]; norm_num

theorem absent (n : ℕ) : score 0 n = 1/2^n := by
  rw [finiteSum]
  simp

theorem quadratic (u : ℝ) (n : ℕ) :
    score u (n+2) = (u+1/2)*score u (n+1) - (u/2)*score u n := by
  rw [step u (n+1), step u n, pow_succ u (n+1)]
  ring

/-! Binary retrieval and the collision probability term. -/

theorem chooseBinary (a b : ℝ) :
    max a b = (a+b+|a-b|)/2 := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem binaryAdvantage (a b : ℝ) (h : a+b=1) :
    max a b - 1/2 = |a-b|/2 := by
  rw [chooseBinary, h]; ring

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

theorem independentSquare
    (w : Ω → ℝ) (p : ι → ℝ) (X : ι → Ω → ℝ)
    (h : ∀ i j, ∑ y, w y * (X i y * X j y) = if i=j then (1:ℝ) else 0) :
    ∑ y, w y * (∑ i, p i * X i y)^2 = ∑ i, p i ^ 2 := by
  calc
    _ = ∑ y, ∑ i, ∑ j, p i * p j * (w y * (X i y * X j y)) := by
      apply sum_congr rfl
      intro y _
      rw [sq, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, p i * p j * (∑ y, w y * (X i y * X j y)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
    _ = _ := by simp [h, sq]


theorem binaryCollision
    (w : Ω → ℝ) (p : ι → ℝ) (X : ι → Ω → ℝ)
    (a b : Ω → ℝ)
    (h : ∀ i j, ∑ y, w y * (X i y * X j y) = if i=j then (1:ℝ) else 0)
    (h₁ : ∀ y, a y+b y=1) (h₂ : ∀ y, a y - b y = ∑ i, p i * X i y) :
    ∑ y, w y * (max (a y) (b y) - 1/2)^2 = (∑ i, p i ^ 2)/4 := by
  rw [← independentSquare w p X h]
  conv_rhs => rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro y _
  rw [binaryAdvantage (a y) (b y) (h₁ y), h₂ y, div_pow, sq_abs]
  ring

theorem greaterRetention {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (n : ℕ) :
    score u n ≤ score v n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [step, step]
    exact add_le_add (div_le_div_of_nonneg_right ih (by norm_num))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu huv _) (by norm_num))

theorem sandwich {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) (n : ℕ) :
    1/2^n ≤ score u n ∧ score u n ≤ 1 := by
  rw [← absent, ← intact n]
  exact ⟨greaterRetention le_rfl h₀ n, greaterRetention h₀ h₁ n⟩

#print axioms start
#print axioms step
#print axioms unique
#print axioms scaled
#print axioms finiteSum
#print axioms resonant
#print axioms geometric
#print axioms offResonance
#print axioms intact
#print axioms absent
#print axioms quadratic
#print axioms chooseBinary
#print axioms binaryAdvantage
#print axioms independentSquare
#print axioms binaryCollision
#print axioms greaterRetention
#print axioms sandwich

end G26
