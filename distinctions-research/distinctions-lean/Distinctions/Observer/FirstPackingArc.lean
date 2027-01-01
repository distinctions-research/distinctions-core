module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Keeping a quarter turn of the signed pulse histories

Index a history by its number of negative pulses. Each run of five
indices contributes at least one point to the selected arc. A nonzero
integer norm in the quadratic field gives an explicit minimum gap.
-/

noncomputable section
namespace Distinctions.Observer.FirstPacking

open Finset

def phase (N j : ℕ) : ℝ := ((N:ℝ)-2*j)*((Real.sqrt 5-1)/2)

def arc (j : ℕ) : ℝ := Int.fract ((j:ℝ) * (Real.sqrt 5-2))

theorem step_bounds : 23/100 < Real.sqrt 5 - 2 ∧ Real.sqrt 5 - 2 < 24/100 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

theorem arc_nonneg (j : ℕ) : 0 ≤ arc j := Int.fract_nonneg _

theorem arc_lt (j : ℕ) : arc j < 1 := Int.fract_lt_one _

theorem anchors : arc 0 = 0 ∧ arc 1 = Real.sqrt 5 - 2 := by
  have h := step_bounds
  simp only [arc,Nat.cast_zero,zero_mul,Int.fract_zero,Nat.cast_one,one_mul]
  exact ⟨trivial,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩⟩

private theorem advances (j : ℕ) (h : 1/4 < arc (j+1)) :
    arc (j+1) = arc j + (Real.sqrt 5-2) := by
  let z := ⌊(j:ℝ) * (Real.sqrt 5-2)⌋
  let w := ⌊((j+1:ℕ):ℝ) * (Real.sqrt 5-2)⌋
  have hw : arc (j+1) + w = arc j + z + (Real.sqrt 5-2) := by
    unfold arc w z
    rw [Int.fract_add_floor,Int.fract_add_floor,Nat.cast_succ]
    ring
  have h₁ : (w:ℝ) < z+1 := by linarith [step_bounds.2,arc_lt j]
  have h₂ : (z:ℝ) < w+1 := by linarith [step_bounds.1,arc_nonneg j,arc_lt (j+1)]
  have e₁ : w < z+1 := by exact_mod_cast h₁
  have e₂ : z < w+1 := by exact_mod_cast h₂
  have e : w = z := by omega
  rw [e] at hw
  linarith

theorem five (n : ℕ) : ∃ j, n ≤ j ∧ j < n+5 ∧ arc j ≤ 1/4 := by
  by_contra! he
  have h (j : ℕ) (h₁ : n ≤ j) (h₂ : j < n+4) := advances j (he (j+1) (by omega) (by omega))
  linarith only [step_bounds.1,arc_lt (n+4),he n le_rfl (by omega),
    h n le_rfl (by omega), h (n+1) (by omega) (by omega),
    h (n+2) (by omega) (by omega), h (n+3) (by omega) (by omega)]

def indices (N : ℕ) : Finset ℕ := (range N).filter fun i => arc i ≤ 1/4

theorem count (N : ℕ) : N / 5 ≤ (indices N).card := by
  choose f hf using fun n : ℕ => five (5*n)
  rw [← card_range (N/5)]
  apply card_le_card_of_injOn f
  · intro i hi
    have hi' := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by have h := (hf i).2.1; omega),(hf i).2.2⟩
  · intro i _ j _ h
    have hi := hf i
    have hj := hf j
    omega

private theorem integral (q p : ℤ) (hq : q ≠ 0) :
    1 ≤ |(q:ℝ) * Real.sqrt 5 - p| * |(q:ℝ) * Real.sqrt 5 + p| := by
  have hi : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by decide).irrational_sqrt
  have h₁ := (hi.intCast_mul hq).ne_int p
  have h₂ := (hi.intCast_mul hq).ne_int (-p)
  rw [Int.cast_neg] at h₂
  have h₃ : (q:ℝ) * Real.sqrt 5 + p ≠ 0 := by exact fun h => h₂ (eq_neg_of_add_eq_zero_left h)
  have he : ((q:ℝ) * Real.sqrt 5 - p) * ((q:ℝ) * Real.sqrt 5 + p) =
      ((5*q^2-p^2 : ℤ) : ℝ) := by
    push_cast
    rw [mul_comm,← sq_sub_sq,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  rw [← abs_mul,he]
  have hn : (5*q^2-p^2 : ℤ) ≠ 0 := by
    have hh : ((5*q^2-p^2 : ℤ) : ℝ) ≠ 0 := he ▸ mul_ne_zero (sub_ne_zero.mpr h₁) h₃
    exact_mod_cast hh
  have ha : (1:ℤ) ≤ |5*q^2-p^2| := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact le_trans (by omega) (neg_le_abs _)
    · exact le_trans (by omega) (le_abs_self _)
  exact_mod_cast ha

theorem gap {N i j : ℕ} (hi : i < N) (hj : j < N) (hne : i ≠ j) :
    1 ≤ 6 * (N:ℝ) * |arc i - arc j| := by
  let q : ℤ := (i:ℤ)-j
  let p : ℤ := 2*q + ⌊(i:ℝ) * (Real.sqrt 5-2)⌋ - ⌊(j:ℝ) * (Real.sqrt 5-2)⌋
  have e : (q:ℝ) * Real.sqrt 5 - p = arc i - arc j := by
    unfold p q arc Int.fract
    push_cast
    ring
  have h₀ := integral q p (by unfold q; omega)
  rw [e] at h₀
  have hq : |(q:ℝ)| ≤ N := by
    have h : |q| ≤ (N:ℤ) := abs_le.mpr (by unfold q; omega)
    exact_mod_cast h
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hu : |arc i - arc j| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [arc_lt i,arc_lt j,arc_nonneg i,arc_nonneg j]
  have hs : |(q:ℝ) * Real.sqrt 5 + p| ≤ 6 * N := by
    rw [show (q:ℝ) * Real.sqrt 5 + p =
      2*((q:ℝ) * Real.sqrt 5) - (arc i-arc j) by linarith only [e]]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have ht := mul_le_mul hq (show Real.sqrt 5 ≤ 5/2 by linarith [step_bounds.2])
      (Real.sqrt_nonneg _) (Nat.cast_nonneg N)
    linarith
  rw [mul_comm]
  exact h₀.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg _))

end Distinctions.Observer.FirstPacking
