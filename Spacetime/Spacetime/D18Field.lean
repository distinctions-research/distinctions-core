module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Finite weighted Laplacian, real response fields, and the gap.
The energy sums ordered pairs and pays half on each orientation.
-/
namespace Compose18.Field
noncomputable section
open Finset
variable {V I : Type*} [Fintype V] [Fintype I]

def lap (w : V → V → ℝ) (f : V → ℝ) (v : V) : ℝ :=
  ∑ u, w v u * (f v - f u)

def energy (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ v, ∑ u, w v u * (f v - f u)^2 / 2

def size (f : V → ℝ) : ℝ := ∑ v, (f v)^2

def Poincare (w : V → V → ℝ) (g : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ v, f v = 0 → g * size f ≤ energy w f

theorem energy_eq (w : V → V → ℝ) (hs : ∀ v u, w v u = w u v)
    (f : V → ℝ) : energy w f = ∑ v, f v * lap w f v := by
  have rev : (∑ v, ∑ u, f u * (w u v * (f u - f v))) =
      ∑ v, f v * lap w f v := by
    rw [sum_comm]
    simp only [lap, mul_sum]
  have tot : (∑ v, f v * lap w f v) + (∑ v, ∑ u, f u * (w u v * (f u - f v))) =
      2 * energy w f := by
    unfold energy lap
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    rw [hs u v]
    ring
  rw [rev] at tot
  linarith

/-- Coordinates indexed by i. Each F i is centered across vertices. -/
theorem field_gap {w : V → V → ℝ} {g : ℝ} (hg : Poincare w g)
    (F : I → V → ℝ) (hc : ∀ i, ∑ v, F i v = 0) :
    g * (∑ i, size (F i)) ≤ ∑ i, energy w (F i) := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => hg _ (hc i)

/-- The total pairwise separation is exactly twice the single-vertex
second moment times the number of vertices. -/
theorem spread (f : V → ℝ) (h : ∑ v, f v = 0) :
    (∑ v, ∑ u, (f v - f u)^2) = 2 * (Fintype.card V : ℝ) * size f := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
    ← mul_sum, h, mul_zero, sub_zero, card_univ, nsmul_eq_mul, size]
  ring

variable [DecidableEq V]

/-- b is any common offset. The constant term vanishes by centering. -/
theorem screened_identity (w : V → V → ℝ) (hs : ∀ v u, w v u = w u v)
    (F : V → V → ℝ) (hc : ∀ i, ∑ v, F i v = 0) (r b : ℝ)
    (solves : ∀ i v, lap w (F i) v + r * F i v = (if v = i then 1 else 0) - b)
    (i : V) :
    energy w (F i) + r * size (F i) = F i i := by
  rw [energy_eq w hs, size, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ v, ((if v = i then F i v else 0) - F i v * b) := by
      apply sum_congr rfl
      intro v _
      have e := congrArg (fun x : ℝ => F i v * x) (solves i v)
      by_cases h : v = i <;> simp only [h, ite_true, ite_false] at e ⊢ <;> linarith only [e]
    _ = _ := by simp [sum_sub_distrib, ← sum_mul, hc]

theorem screened_gap {w : V → V → ℝ} (hs : ∀ v u, w v u = w u v)
    {g : ℝ} (hg : Poincare w g)
    (F : V → V → ℝ) (hc : ∀ i, ∑ v, F i v = 0) (r b : ℝ)
    (solves : ∀ i v, lap w (F i) v + r * F i v = (if v = i then 1 else 0) - b) :
    (g + r) * (∑ i, size (F i)) ≤ ∑ i, F i i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [add_mul, ← screened_identity w hs F hc r b solves i]
  exact add_le_add (hg _ (hc i)) le_rfl

#print axioms energy_eq
#print axioms field_gap
#print axioms spread
#print axioms screened_identity
#print axioms screened_gap
end
end Compose18.Field
