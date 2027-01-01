module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Checked scalar implications. The trace norm, information inequality,
and local spin laws from which these hypotheses arise are on paper. -/
noncomputable section
namespace Distinctions.Leakage

inductive History where
| stop
| touch
| grow (left right : History)

def bound (a q C : ℝ) : History → ℝ
| .stop => 0
| .touch => 1
| .grow u v => a + q * max (bound a q C u) (bound a q C v)
  + C * bound a q C u * bound a q C v

def privateTree : History → Prop
| .stop => True
| .touch => False
| .grow u v => privateTree u ∧ privateTree v

theorem inductive_trap (a q C z : ℝ) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hc : 0 ≤ C) (hz : 0 ≤ z) (step : a + q*z + C*z*z ≤ z)
    (t : History) (h : privateTree t) :
    0 ≤ bound a q C t ∧ bound a q C t ≤ z := by
  induction t with
  | stop => exact ⟨le_rfl,hz⟩
  | touch => exact False.elim h
  | grow u v lu rv =>
    obtain ⟨hu,hv⟩ := h
    obtain ⟨h1,h2⟩ := lu hu
    obtain ⟨h3,h4⟩ := rv hv
    rw [bound]
    have hm := max_le h2 h4
    have h0 := h1.trans (le_max_left (bound a q C u) (bound a q C v))
    constructor
    · exact add_nonneg (add_nonneg ha (mul_nonneg hq h0))
        (mul_nonneg (mul_nonneg hc h1) h3)
    · apply le_trans _ step
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm hq))
        (mul_le_mul (mul_le_mul_of_nonneg_left h2 hc) h4 h3 (mul_nonneg hc hz))

theorem witness (t : History) (h : privateTree t) :
    bound (95/1000000) (832/1000) 4 t ≤ 6/10000 := by
  exact (inductive_trap (95/1000000) (832/1000) 4 (6/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) t h).2

theorem extinct (p u v : ℝ) (hp : 0 ≤ p) (hs : p ≤ 1/4) (hu : 0 ≤ u)
    (hy : 0 ≤ v) (hx : u ≤ 2*p) (hz : v ≤ 2*p) :
    p + (1-p)*u*v ≤ 2*p := by
  have h := mul_le_mul hx hz hy (by linarith : 0 ≤ 2*p)
  have h1 := mul_nonneg hp (mul_nonneg hu hy)
  nlinarith [mul_le_mul_of_nonneg_right hs hp]

/-- Any total accessible information accounting for per-step costs gives a budget. -/
theorem budget (pay stock : ℕ → ℝ) (cap : ℝ) (N : ℕ)
    (init : 0 ≤ stock 0) (fin : stock N ≤ cap)
    (cost : ∀ i, pay i ≤ stock (i+1) - stock i) :
    ∑ i ∈ Finset.range N, pay i ≤ cap := by
  suffices ∀ n : ℕ, ∑ i ∈ Finset.range n, pay i ≤ stock n - stock 0 by
    exact (this N).trans (by linarith)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [cost n]

theorem front (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : y ≤ x) (ht : 0 ≤ t) :
    t*(x^5+31*y^5) ≤ t*(x+y)^5 := by
  have d : 0 ≤ x^2-y^2 := by nlinarith
  have d3 : 0 ≤ x^3-y^3 := by
    nlinarith [mul_nonneg d hx, mul_nonneg (sub_nonneg.mpr hxy) (sq_nonneg y)]
  have d4 : 0 ≤ x^4-y^4 := by
    nlinarith [mul_nonneg d (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  apply mul_le_mul_of_nonneg_left _ ht
  linarith only [mul_nonneg d4 hy, mul_nonneg d3 (sq_nonneg y),
     mul_nonneg d (pow_nonneg hy 3),mul_nonneg (sub_nonneg.mpr hxy) (pow_nonneg hy 4)]

/-- If a projection has the value 0 in the vacuum it cannot have 1 in its spectrum.
Here a scalar test on a putative eigenvector suffices. -/
theorem noSharp (p z : ℝ) (hp : 0 < p) (proj : z * z = z)
    (vacuum : z ≤ 1 - p) : z = 0 := by
  have hzero : z * (z - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hzero with h | h
  · exact h
  · linarith

/-- Finite version of the local decomposition cost estimate in 14E.
Zero reciprocal here represents an infinite required cost. -/
theorem inverseCost (D reci : ℕ → ℝ) (N : ℕ) (c B : ℝ) (hc : 0 < c)
    (pos : ∀ t, 0 ≤ reci t) (cor : ∀ t, c * reci t ≤ D t)
    (cap : ∑ t ∈ Finset.range N, (D t)^2 ≤ B) :
    c^2 * ∑ t ∈ Finset.range N, (reci t)^2 ≤ B := by
  rw [Finset.mul_sum]
  apply le_trans _ cap
  apply Finset.sum_le_sum
  intro t _
  have h0 := mul_nonneg hc.le (pos t)
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 (cor t) 2

/-- Every exceptional round incurs a minimum cost, independent of which
fragment attains the maximum in that round. -/
theorem exceptionalRounds (pay stock : ℕ → ℝ) (cap rate : ℝ) (N : ℕ)
    (init : 0 ≤ stock 0) (fin : stock N ≤ cap)
    (step : ∀ i, pay i ≤ stock (i+1) - stock i) (pos : ∀ i, 0 ≤ pay i)
    (bad : Finset ℕ) (sub : bad ⊆ Finset.range N)
    (cost : ∀ i ∈ bad, rate ≤ pay i) : (bad.card : ℝ) * rate ≤ cap := by
  have a := Finset.sum_le_sum cost
  have b := Finset.sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => pos t)
  have c := (a.trans b).trans (budget pay stock cap N init fin step)
  simpa using c

end Distinctions.Leakage
