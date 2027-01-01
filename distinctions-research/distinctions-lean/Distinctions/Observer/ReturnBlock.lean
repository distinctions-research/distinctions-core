module

public import Distinctions.Observer.ReturnInfo
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-!
# Repeated independent cells

An additive score on a product law has one identical contribution per
coordinate. The log likelihood ratio gives the block cost, with no
positivity requirement on the actual distribution.
-/

noncomputable section
namespace Distinctions.Observer.ReturnArrow
open Finset Real

variable {A I : Type*} [Fintype A] [Fintype I]

def block (p : A → ℝ) (x : I → A) := ∏ i, p (x i)

variable [DecidableEq I]

theorem block_mass (p : A → ℝ) (mass : ∑ a, p a = 1) :
    ∑ x : I → A, block p x = 1 := by
  classical
  unfold block
  rw [← Fintype.prod_sum (κ := fun _ : I => A) (fun _ a => p a)]
  simp [mass]

theorem additive (p g : A → ℝ) (mass : ∑ a, p a = 1) :
    ∑ x : I → A, block p x * ∑ i, g (x i) =
      (Fintype.card I : ℝ) * ∑ a, p a * g a := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  have one (i : I) : ∑ x : I → A, block p x * g (x i) = ∑ a, p a * g a := by
    let w := fun (j : I) (a : A) => p a * (if j = i then g a else 1)
    have atx (x : I → A) : block p x * g (x i) = ∏ j, w j (x j) := by
      unfold w block
      rw [prod_mul_distrib]
      simp
    simp_rw [atx]
    rw [← Fintype.prod_sum (κ := fun _ : I => A) w]
    have each (j : I) : ∑ a, w j a = if j = i then ∑ a, p a * g a else 1 := by
      by_cases h : j = i <;> simp [w,h,mass]
    simp_rw [each]
    simp
  simp_rw [one]
  simp [mul_sum]

theorem block_cost (p q : A → ℝ) (mass : ∑ a, p a = 1) (ref : ∀ a, q a ≠ 0) :
    cost (block (I := I) p) (block q) = Fintype.card I * cost p q := by
  let g := fun a => log (p a / q a)
  have point (x : I → A) :
      block p x * log (block p x / block q x) = block p x * ∑ i, g (x i) := by
    by_cases zero : block p x = 0
    · simp [zero]
    have nz (i : I) : p (x i) ≠ 0 :=
      fun hi => zero (prod_eq_zero (mem_univ i) hi)
    unfold block g
    rw [← prod_div_distrib, log_prod _ _ (fun i _ => div_ne_zero (nz i) (ref _))]
  unfold cost
  simp_rw [point]
  rw [additive p g mass, mul_div_assoc]

end Distinctions.Observer.ReturnArrow
