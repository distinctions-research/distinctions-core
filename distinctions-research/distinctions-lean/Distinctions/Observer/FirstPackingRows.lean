module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Squared overlap in one ordered row

Each off-diagonal entry has a side and a positive distance from the
diagonal. A telescoping difference dominates the inverse-square tail
on each side. The finite proof needs no estimate of an infinite sum.
-/

noncomputable section
namespace Distinctions.Observer.FirstPacking

open Finset

private def weight (n : ℕ) : ℝ := 2 * (1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 2))

private theorem majorant (n : ℕ) : 1 / ((n:ℝ)+1)^2 ≤ weight n := by
  unfold weight
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem tail (m : ℕ) : ∑ n ∈ range m, weight n ≤ 2 := by
  have h : ∑ n ∈ range m, weight n = 2 * (1 - 1 / ((m:ℝ)+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,weight,Nat.cast_succ,add_assoc (m:ℝ),one_add_one_eq_two]
      ring
  rw [h]
  linarith [show 0 ≤ 1 / ((m:ℝ)+1) by positivity]

variable {m : ℕ}

private def slot (i j : Fin m) : Bool × ℕ :=
  (decide (j.val < i.val), (i.val - j.val + (j.val - i.val) : ℕ) - 1)

private theorem slot_inj (i : Fin m) :
    Set.InjOn (slot i) (↑(univ.erase i) : Set (Fin m)) := by
  intro j hj k hk he
  have hj' := (mem_erase.mp hj).1
  have hk' := (mem_erase.mp hk).1
  simp only [slot,Prod.mk.injEq,decide_eq_decide] at he
  omega

private theorem slot_range (i : Fin m) :
    (univ.erase i).image (slot i) ⊆ (univ : Finset Bool) ×ˢ range m := by
  intro p hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (by simp only [slot]; omega)⟩

theorem row (i : Fin m) (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j) (hi : a i = 1)
    {C : ℝ} (h : ∀ j, i ≠ j → a j * ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ) ≤ C) :
    ∑ j, (a j)^2 ≤ 1 + 4*C^2 := by
  have hu : ∑ j ∈ univ.erase i, (a j)^2 ≤
      ∑ x ∈ (univ : Finset Bool) ×ˢ range m, C^2 * weight x.2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (slot_range i)
      (fun p _ _ => mul_nonneg (sq_nonneg C) ((by positivity : 0 ≤
        1/((p.2:ℝ)+1)^2).trans (majorant p.2))))
    rw [sum_image (slot_inj i)]
    apply sum_le_sum
    intro j hj
    have hij := (mem_erase.mp hj).1.symm
    have hd : ((slot i j).2 : ℝ) + 1 = ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ) := by
      exact_mod_cast (show (slot i j).2 + 1 = (i.val - j.val + (j.val - i.val) : ℕ) by
        simp only [slot]; omega)
    apply le_trans _ (mul_le_mul_of_nonneg_left (majorant (slot i j).2) (sq_nonneg C))
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),hd,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (ha j) (Nat.cast_nonneg _)) (h j hij) 2
  rw [sum_product] at hu
  simp only [← mul_sum,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at hu
  rw [← add_sum_erase _ _ (mem_univ i),hi,one_pow]
  linarith only [hu,mul_le_mul_of_nonneg_left (tail m) (sq_nonneg C)]

end Distinctions.Observer.FirstPacking
