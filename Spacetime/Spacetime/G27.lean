module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Gravity XXVII. Algebra of covariance constraints on a tree of blocks. -/
namespace G27
open Finset

theorem halfSquare (x y : ℝ) : x*y ≤ (x^2+y^2)/2 := by
  nlinarith [sq_nonneg (x-y)]

theorem weightedCross (k x y z c : ℝ) (hk : 0 ≤ k)
    (hc : c ≤ k*z) (hz : z ≤ (x+y)/2) : c ≤ k*(x+y)/2 := by
  calc
    _ ≤ k*((x+y)/2) := hc.trans (mul_le_mul_of_nonneg_left hz hk)
    _ = _ := by ring

theorem halfBlock (k x y c : ℝ) (h : c ≤ k*(x+y)/2) :
    (x+y+2*c)/4 ≤ ((1+k)/2)*((x+y)/2) := by
  linarith

theorem pairBound (k x y z c : ℝ) (hk : 0 ≤ k)
    (hc : c ≤ k*z) (hz : z ≤ (x+y)/2) :
    (x+y+2*c)/4 ≤ ((1+k)/2)*((x+y)/2) :=
  halfBlock k x y c (weightedCross k x y z c hk hc hz)

theorem treeBound (S : ℕ → ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h0 : ∀ i, S 0 i ≤ 1)
    (hs : ∀ n i, S (n+1) i ≤ q * ((S n (2*i)+S n (2*i+1))/2))
    (r i : ℕ) : S r i ≤ q^r := by
  induction r generalizing i with
  | zero => simpa using h0 i
  | succ r ih =>
    calc
      _ ≤ q * ((S r (2*i) + S r (2*i+1))/2) := hs r i
      _ ≤ q * q^r := by
        apply mul_le_mul_of_nonneg_left _ hq
        linarith [ih (2*i), ih (2*i+1)]
      _ = _ := by ring

theorem meanBound (g s b : ℝ) (hb : 0 ≤ b)
    (hm : (g/2)^2 ≤ s) (hs : s ≤ b^2) : g ≤ 2*b := by
  by_contra! bad
  nlinarith

theorem errorBudget (g : ℕ → ℝ) (eps : ℝ)
    (h : ∀ j, g 0 - g j ≤ 2 * (j:ℝ) * eps)
    (n : ℕ) :
    (n:ℝ)*g 0 - ∑ j ∈ range n, g j ≤ (n:ℝ)*((n:ℝ)-1)*eps := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith [h n]

theorem approximateReturn (g : ℕ → ℝ) (eps b : ℝ)
    (h : ∀ j, g 0 - g j ≤ 2 * (j:ℝ) * eps)
    (n : ℕ) (hn : 0 < (n:ℝ))
    (havg : ∑ j ∈ range n, g j ≤ (n:ℝ)*b) :
    g 0 ≤ b + ((n:ℝ)-1)*eps := by
  apply le_of_mul_le_mul_left _ hn
  linarith [errorBudget g eps h n]

theorem exactReturn (g : ℕ → ℝ) (b : ℝ)
    (h : ∀ j, g 0 ≤ g j) (n : ℕ) (hn : 0 < (n:ℝ))
    (havg : ∑ j ∈ range n, g j ≤ (n:ℝ)*b) : g 0 ≤ b := by
  have e : ∀ j, g 0 - g j ≤ 2 * (j:ℝ) * 0 := by
    intro j
    simpa using sub_nonpos.mpr (h j)
  simpa using approximateReturn g 0 b e n hn havg

#print axioms halfSquare
#print axioms weightedCross
#print axioms halfBlock
#print axioms pairBound
#print axioms treeBound
#print axioms meanBound
#print axioms errorBudget
#print axioms approximateReturn
#print axioms exactReturn
end G27
