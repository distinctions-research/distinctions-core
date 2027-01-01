module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Integer scores and the flat face
Small networks and the entropy cone §§3.1–3.2,
A flat boundary in the entropy cone §§1–3.
The information inequalities and the representation of the graph as a deficit
are explicit hypotheses. The deductions below use no entropy axioms. -/
namespace Distinctions.Boundary

/-- A normalized DFZ inequality with a numerator bounded by half the denominator.
The integer lattice of the two surrogate scores removes the remaining half unit. -/
theorem round_scores (k : ℕ) (j g : ℤ) (d J G a r : ℝ)
    (hd : 0 ≤ d) (hr : 0 < r) (ha : 2*a ≤ r)
    (hj : (j:ℝ) ≤ J + 15*d) (hg : G ≤ (g:ℝ) + 24*d)
    (h : J ≤ a/r + (k:ℝ)*G) :
    (j:ℝ) - (k:ℝ)*g ≤ (30+48*(k:ℝ))*d := by
  have har : a/r ≤ (1/2 : ℝ) := (div_le_iff₀ hr).mpr (by linarith)
  have hkg := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) k)
  have hk : 0 ≤ (30+48*(k:ℝ))*d := by positivity
  by_cases hl : j ≤ (k : ℤ)*g
  · have hle : (j:ℝ) ≤ (k:ℝ)*g := by exact_mod_cast hl
    linarith
  · have h1 : (k:ℤ)*g + 1 ≤ j := by omega
    have h2 : (k:ℝ)*g + 1 ≤ (j:ℝ) := by exact_mod_cast h1
    linarith

/-- A group of at most w jobs. No minimality condition is needed on k. -/
theorem group_score (w k : ℕ) (j g : ℤ) (d J G a : ℝ)
    (hd : 0 ≤ d) (ha : a ≤ w) (hk : 2*w+1 ≤ 2^k) (hpos : 1 ≤ k)
    (hj : (j:ℝ) ≤ J + 15*d) (hg : G ≤ (g:ℝ) + 24*d)
    (h : J ≤ a/((2:ℝ)^k-1) + (k:ℝ)*G) :
    (j:ℝ) - (k:ℝ)*g ≤ (30+48*(k:ℝ))*d := by
  have hpow : 2*(w:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast hk
  have hlt : (1:ℝ) < 2^k := one_lt_pow₀ (by norm_num) (by omega)
  exact round_scores k j g d J G a _ hd (by linarith) (by linarith) hj hg h

theorem aggregate {ι : Type} (s : Finset ι) (p d : ι → ℝ) (j g : ι → ℤ)
    (k : ℕ) (z x : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hj : ∑ i ∈ s, p i * j i = 2*z-x)
    (hg : ∑ i ∈ s, p i * g i = 0)
    (h : ∀ i ∈ s, (j i:ℝ) - (k:ℝ)*g i ≤ (30+48*(k:ℝ))*d i) :
    (2*z-x)/(30+48*(k:ℝ)) ≤ ∑ i ∈ s, p i * d i := by
  rw [div_le_iff₀ (by positivity), mul_comm (∑ i ∈ s, p i * d i)]
  calc
    2*z-x = ∑ i ∈ s, p i * ((j i:ℝ) - (k:ℝ)*g i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hj]
      have hh : ∑ i ∈ s, p i * ((k:ℝ)*g i) = 0 := by
        simp_rw [mul_left_comm (p _) (k:ℝ)]
        rw [← Finset.mul_sum, hg, mul_zero]
      rw [hh,sub_zero]
    _ ≤ ∑ i ∈ s, p i * ((30+48*(k:ℝ))*d i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hp i hi)
    _ = _ := by
      simp_rw [mul_left_comm (p _) (30+48*(k:ℝ)), Finset.mul_sum]

/-- The two points and one ray generate exactly the proposed side of the plane. -/
theorem generators (z x : ℝ) :
    (0 ≤ z ∧ z ≤ 1 ∧ 2*z ≤ x) ↔
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b=1 ∧ z=b ∧ x=2*b+c := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨1-z,z,x-2*z,by linarith,h₁,by linarith,by linarith,rfl,by linarith⟩
  · rintro ⟨a,b,c,h₁,h₂,h₃,h₄,rfl,rfl⟩
    exact ⟨h₂,by linarith,by linarith⟩

/-- The geometric implication of convexity, the three codes and the grouped bound. -/
theorem flat_face (D : ℝ → ℝ → ℝ) (k : ℕ)
    (nn : ∀ z x, 0 ≤ z → z ≤ 1 → 0 ≤ x → 0 ≤ D z x)
    (conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      D t (2*t) ≤ (1-t)*D 0 0 + t*D 1 2)
    (zero : D 0 0 = 0) (one : D 1 2 = 0)
    (ray : ∀ z x u, 0 ≤ z → z ≤ 1 → 0 ≤ x → 0 ≤ u → D z (x+u) ≤ D z x)
    (z x : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hx : 0 ≤ x)
    (low : (2*z-x)/(30+48*(k:ℝ)) ≤ D z x) :
    D z x = 0 ↔ 2*z ≤ x := by
  constructor
  · intro h
    rw [div_le_iff₀ (by positivity),h,zero_mul] at low
    linarith
  · intro h
    have hc := conv z hz hz'
    rw [zero,one] at hc
    have hr := ray z (2*z) (x-2*z) hz hz' (by linarith) (by linarith)
    rw [show 2*z + (x - 2*z) = x by linarith] at hr
    exact le_antisymm (by linarith) (nn z x hz hz' hx)

end Distinctions.Boundary
