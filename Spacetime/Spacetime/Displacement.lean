module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Balanced two-level exchange, at any age.

Each sector has two letter counts r² and s² with r² + s² = n.
One real column (a,u,v) is the real or imaginary part of the state.
The sector arrow matrix in units of the common magnitude of both
eigenvalues is
  (0, r, -s)
  (r, d-1, 0)
  (-s, 0, d+1)    where d = r² - s².
The uniform-coupling row (1,r,s) has eigenvalue d. For evolution
from (1,0,0), its projection has unit squared modulus at every age.
The sector theorem takes only this invariant and normalization.
No particular phase, spectrum on the remaining plane, or waiting
time is prescribed. The finite average uses the second count moment.
-/

namespace Displacement
noncomputable section

structure Column where
  a : ℝ
  u : ℝ
  v : ℝ

def energy (x : Column) : ℝ := x.a ^ 2 + x.u ^ 2 + x.v ^ 2
def spread (x : Column) : ℝ := x.u ^ 2 + x.v ^ 2
def row (r s : ℝ) (x : Column) : ℝ := x.a + r*x.u + s*x.v
def home (r s : ℝ) (x : Column) : ℝ := r*x.u - s*x.v
def arrow (r s : ℝ) (x : Column) : Column :=
  ⟨home r s x, r*x.a + (r^2-s^2-1)*x.u, -s*x.a + (r^2-s^2+1)*x.v⟩

theorem uniformRow (r s : ℝ) (x : Column) :
    row r s (arrow r s x) = (r^2 - s^2) * row r s x := by
  unfold row arrow home
  dsimp only
  ring

theorem pythagoras (r s : ℝ) (x : Column) :
    (r^2+s^2)*spread x - home r s x ^ 2 = (s*x.u+r*x.v)^2 := by
  unfold home spread
  ring

private theorem squareEstimate (p q : ℝ) : (p-q)^2 ≤ 2*p^2+2*q^2 := by
  nlinarith [sq_nonneg (p+q)]

private theorem three (a b c x y z : ℝ) :
    (a*x+b*y+c*z)^2 ≤ (a^2+b^2+c^2)*(x^2+y^2+z^2) := by
  have h : (a^2+b^2+c^2)*(x^2+y^2+z^2) - (a*x+b*y+c*z)^2 =
      (a*y-b*x)^2 + (a*z-c*x)^2 + (b*z-c*y)^2 := by ring
  apply sub_nonneg.mp
  rw [h]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- Decomposition using the normalization and the uniform row together.
It gives a smaller constant than bounding the two coordinates separately. -/
theorem columnBound (r s n d : ℝ) (x : Column)
    (hn : r^2+s^2=n) (hd : r^2-s^2=d) :
    n^2 * (s*x.u+r*x.v)^2 ≤
    2*n^2 * row r s x ^ 2 + 2*(n^2+n*d^2)*energy x := by
  have h1 : (2*r*s)^2 ≤ n^2 := by
    rw [← hn]
    nlinarith [sq_nonneg (r^2-s^2)]
  have h2 : (2*r*s)^2 + (d*s)^2+(-d*r)^2 ≤ n^2+n*d^2 := by
    rw [← hn] at *
    nlinarith only [h1]
  have h3 : n * (s*x.u+r*x.v) = 2*r*s * row r s x -
      (2*r*s*x.a+d*s*x.u+(-d*r)*x.v) := by
    rw [← hn, ← hd]
    unfold row
    ring
  have h4 : 0 ≤ energy x :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  rw [← mul_pow, h3]
  refine (squareEstimate _ _).trans ?_
  have h5 := (three (2*r*s) (d*s) (-d*r) x.a x.u x.v).trans
    (mul_le_mul_of_nonneg_right h2 h4)
  rw [mul_pow]
  unfold energy
  nlinarith only [h5, mul_le_mul_of_nonneg_right h1 (sq_nonneg (row r s x))]


/-- The two columns are the real and imaginary parts at one arbitrary age. -/
structure Block (n : ℝ) where
  r : ℝ
  s : ℝ
  x : Column
  y : Column
  count : r^2+s^2=n
  unit : energy x+energy y=1
  invariant : row r s x ^ 2 + row r s y ^ 2=1

variable {n : ℝ}
def imbalance (z : Block n) : ℝ := z.r^2-z.s^2
def moved (z : Block n) : ℝ := spread z.x + spread z.y
def speedSq (z : Block n) : ℝ :=
  home z.r z.s z.x ^ 2 + home z.r z.s z.y ^ 2
def loss (z : Block n) : ℝ := n * moved z - speedSq z

theorem exactDifference (z : Block n) :
    loss z = (z.s*z.x.u+z.r*z.x.v)^2 + (z.s*z.y.u+z.r*z.y.v)^2 := by
  have hx := pythagoras z.r z.s z.x
  have hy := pythagoras z.r z.s z.y
  rw [z.count] at hx hy
  unfold loss moved speedSq
  linarith only [hx,hy]

theorem nonnegative (z : Block n) : 0 ≤ loss z := by
  rw [exactDifference]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem sectorBound (z : Block n) (hn : 0 < n) :
    loss z ≤ 4 + (2/n) * imbalance z ^ 2 := by
  have h := add_le_add (columnBound z.r z.s n (imbalance z) z.x z.count rfl)
    (columnBound z.r z.s n (imbalance z) z.y z.count rfl)
  have h1 : n^2 * loss z ≤ 4*n^2 + 2*n*imbalance z ^ 2 := by
    rw [exactDifference]
    linarith only [h,congrArg (fun q : ℝ => 2*n^2*q) z.invariant,
      congrArg (fun q : ℝ => 2*(n^2+n*imbalance z^2)*q) z.unit]
  have h2 : n * loss z ≤ 4*n + 2*imbalance z^2 := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h1]
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hn]
  linarith only [h2]

/-- Weighted population including any correlated sectors with this second moment. -/
theorem anyAge {ι : Type*} (I : Finset ι) (w : ι → ℝ) (z : ι → Block n)
    (hn : 0 < n) (hw : ∀ i ∈ I, 0 ≤ w i) (mass : ∑ i ∈ I, w i = 1)
    (variance : ∑ i ∈ I, w i * imbalance (z i)^2 = n) :
    0 ≤ (∑ i ∈ I, w i * moved (z i)) - (∑ i ∈ I, w i * speedSq (z i))/n ∧
    (∑ i ∈ I, w i * moved (z i)) - (∑ i ∈ I, w i * speedSq (z i))/n ≤ 6/n := by
  have h0 : 0 ≤ ∑ i ∈ I, w i * loss (z i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (nonnegative (z i))
  have h1 : (∑ i ∈ I, w i * loss (z i)) ≤ 6 := by
    calc
      _ ≤ ∑ i ∈ I, (4*w i + (2/n)*(w i * imbalance (z i)^2)) := by
        apply Finset.sum_le_sum
        intro i hi
        have a := mul_le_mul_of_nonneg_left (sectorBound (z i) hn) (hw i hi)
        linarith only [a]
      _ = 6 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mass, variance,
          div_mul_cancel₀ _ hn.ne']
        norm_num
  have h2 : (∑ i ∈ I, w i * loss (z i)) =
      n*(∑ i ∈ I, w i * moved (z i)) - ∑ i ∈ I, w i * speedSq (z i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold loss
    ring
  rw [h2] at h0 h1
  constructor
  · rw [sub_nonneg, div_le_iff₀ hn]
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
    linarith

end
end Displacement

#print axioms Displacement.uniformRow
#print axioms Displacement.columnBound
#print axioms Displacement.exactDifference
#print axioms Displacement.sectorBound
#print axioms Displacement.anyAge
