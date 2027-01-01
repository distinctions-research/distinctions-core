module

public import Distinctions.Core.FiniteMatrixQuantum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite return discrepancy

Upper case W denotes the once-around matrix on payload slots.
Every sum counts slots, with no division by their number.
-/
noncomputable section
namespace Distinctions.Return
open Matrix FiniteMatrixQuantum Finset
variable {ι : Type} [Fintype ι]

def damage (W : Op ι) : ℝ := (Fintype.card ι : ℝ) - W.trace.re

theorem cut_damage (A B : Op ι) : damage (A * B) = damage (B * A) := by
  rw [damage, damage, trace_mul_comm]

theorem reverse_damage (W : Op ι) : damage Wᴴ = damage W := by
  simp [damage, trace_conjTranspose, Complex.star_def]

theorem squares (A : Op ι) :
    (Aᴴ * A).trace.re = ∑ i, ∑ j, Complex.normSq (A j i) := by
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

variable [DecidableEq ι] {W : Op ι}

theorem frobenius (hw : Wᴴ * W = 1) :
    (∑ i, ∑ j, Complex.normSq ((1 - W) j i)) = 2 * damage W := by
  rw [← squares, conjTranspose_sub, conjTranspose_one, sub_mul, one_mul,
    mul_sub, mul_one, hw, trace_sub, trace_sub, trace_sub, trace_one, trace_conjTranspose]
  simp only [damage, Complex.sub_re, Complex.natCast_re, Complex.star_def, Complex.conj_re]
  ring

theorem damage_nonneg (hw : Wᴴ * W = 1) : 0 ≤ damage W := by
  have h : 0 ≤ 2 * damage W := by
    rw [← frobenius hw]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith

theorem perfect (hw : Wᴴ * W = 1) : damage W = 0 ↔ W = 1 := by
  constructor
  · intro hz
    have hs := frobenius hw
    rw [hz, mul_zero] at hs
    have hv := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp hs
    apply Eq.symm
    apply sub_eq_zero.mp
    ext i j
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Complex.normSq_nonneg _)).mp (hv j (mem_univ _)) i (mem_univ _))
  · rintro rfl
    simp [damage, trace_one]

/-- Each slot contributes its squared output amplitude on the difference port. -/
theorem balanced_meter (hw : Wᴴ * W = 1) :
    (∑ i, (∑ j, Complex.normSq ((1 - W) j i)) / 4) = damage W / 2 := by
  rw [← Finset.sum_div, frobenius hw]
  ring

/-- The cut rule is required for arbitrary changes of basis. -/
def Cut (D : Op ι → ℝ) : Prop :=
  ∀ A B : Op ι, Aᴴ * A = 1 → Bᴴ * B = 1 → D (A * B) = D (B * A)

theorem Cut.frame {D : Op ι → ℝ} (h : Cut D) {U : Op ι} (hu : Uᴴ * U = 1)
    (hw : Wᴴ * W = 1) : D (Uᴴ * W * U) = D W := by
  have ha : (Uᴴ * W)ᴴ * (Uᴴ * W) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc, mul_assoc Wᴴ,
      mul_eq_one_comm.mp hu, mul_one, hw]
  rw [h _ _ ha hu, ← mul_assoc, mul_eq_one_comm.mp hu, one_mul]

end Distinctions.Return
