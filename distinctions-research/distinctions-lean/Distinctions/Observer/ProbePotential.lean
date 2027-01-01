module

public import Distinctions.Observer.ProbeCount
public import Distinctions.Observer.ProbeBudget

@[expose] public section

/-!
# How much a probe can spend

The remaining time pays for one probe in each complete block. The
remaining changes pay for a block when its probe detects a mismatch.
One final allowance covers the slots of a truncated block.
-/

noncomputable section
namespace Distinctions.Observer.ProbeScale
open Real

def reserve (m K t j : ℕ) : ℝ :=
  5 * √((K:ℝ)+1) * (√((m:ℝ)+1) - √(t:ℝ)) + 8*((K:ℝ)-j) +
    4*√(m:ℝ)*(√(K:ℝ)-√(j:ℝ)) + max 4 (√(m:ℝ))

theorem reserve_step {t m K j h : ℕ} (ht : t ≤ m) (hj : j ≤ K) (hh : h ≤ 1) :
    1 + 2*(width t j : ℝ)*(h:ℝ) + reserve m K (t+width t j) (j+h) ≤ reserve m K t j := by
  have hb := block_step (t := t) hj
  rcases show h = 0 ∨ h = 1 by omega with rfl|rfl
  · simp only [reserve,Nat.add_zero,Nat.cast_add,Nat.cast_zero,mul_zero,add_zero]
    linarith only [hb]
  · simp only [reserve,Nat.cast_add,Nat.cast_one,mul_one]
    linarith only [hb,detected (j := j) ht]

theorem reserve_end {t m K j : ℕ} (ht : t ≤ m+1) (hj : j ≤ K) :
    max 4 (√(m:ℝ)) ≤ reserve m K t j := by
  have h₁ : (t:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast ht
  have h₂ : (j:ℝ) ≤ K := by exact_mod_cast hj
  have h₃ := sub_nonneg.mpr (Real.sqrt_le_sqrt h₁)
  have h₄ := sub_nonneg.mpr (Real.sqrt_le_sqrt h₂)
  have h₅ := sub_nonneg.mpr h₂
  unfold reserve
  apply le_add_of_nonneg_left
  positivity

theorem reserve_total (m K : ℕ) :
    reserve m K 1 0 ≤ 5*√((m:ℝ)*((K:ℝ)+1)) + 8*K +
      4*√(m:ℝ)*√(K:ℝ) + max 4 (√(m:ℝ)) := by
  have h : √((m:ℝ)+1) ≤ √(m:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)),Real.sqrt_nonneg (m:ℝ)]
  simp only [reserve,Nat.cast_one,Nat.cast_zero,Real.sqrt_one,Real.sqrt_zero,sub_zero]
  rw [Real.sqrt_mul (by positivity : 0 ≤ (m:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg ((K:ℝ)+1))]

end Distinctions.Observer.ProbeScale
