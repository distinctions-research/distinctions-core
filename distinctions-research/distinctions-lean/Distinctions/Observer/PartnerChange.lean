module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Coherent changes of partners

A pair tensor has one index for each client with its physical cell.
A parity test splits both sides into two sectors. The opposite reference
is unbiased, so each sector carries half the squared norm. This forces
contraction by at least a factor of two in squared norm.

A cycle alternates old conjugated tensors and new tensors in fixed slots.
We leave its last edge open, contract the remaining chain and close the
cycle by Cauchy–Schwarz. No common choice of sectors across edges is needed.
-/

noncomputable section
namespace Distinctions.Observer.PartnerChange

open Matrix Finset
open scoped Matrix

variable {I : Type*} [Fintype I]

abbrev Tensor (I : Type*) := Matrix I I ℂ

def mass (A : Tensor I) : ℝ := ∑ i, ∑ j, ‖A i j‖^2

def part (c : I → Bool) (b : Bool) (f : I → ℝ) : ℝ :=
  ∑ i, if c i = b then f i else 0

theorem split_sum (c : I → Bool) (f : I → ℝ) :
    ∑ b, part c b f = ∑ i, f i := by
  unfold part
  rw [Finset.sum_comm]
  simp

/-- Equal bits label the two allowed sectors in the chosen local bases. -/
def Balanced (A : Tensor I) : Prop :=
  ∃ c d : I → Bool, (∀ i j, c i ≠ d j → A i j = 0) ∧
    ∀ b, part c b (fun i => ∑ j, ‖A i j‖^2) = 1/2

variable {A B : Tensor I}

theorem Balanced.normalized (h : Balanced A) : mass A = 1 := by
  obtain ⟨c,d,_,hm⟩ := h
  rw [mass, ← split_sum c, Fintype.sum_bool,hm,hm]
  norm_num

private theorem parts (c : I → Bool) (b : Bool) (g : I → I → ℝ) :
    part c b (fun i => ∑ j, g i j) =
    ∑ i, ∑ j, if c i = b then g i j else 0 := by
  unfold part
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem Balanced.adjoint (h : Balanced A) : Balanced Aᴴ := by
  obtain ⟨c,d,hc,hm⟩ := h
  refine ⟨d,c,fun i j hij => by simp [hc j i (Ne.symm hij)],fun b => ?_⟩
  rw [← hm b]
  simp only [parts, conjTranspose_apply, norm_star]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : c i = d j
  · simp [he]
  simp [hc i j he]

theorem cs {J : Type*} [Fintype J] (u v : J → ℂ) :
    ‖∑ j, u j * v j‖^2 ≤ (∑ j, ‖u j‖^2) * ∑ j, ‖v j‖^2 := by
  have h := norm_sum_le univ (fun j => u j * v j)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ _ _)

/-- The one-half bound for every vector follows from the sector test. -/
theorem Balanced.contract (h : Balanced A) (v : I → ℂ) :
    ∑ i, ‖∑ j, A i j * v j‖^2 ≤ (1/2 : ℝ) * ∑ j, ‖v j‖^2 := by
  obtain ⟨c,d,hc,hm⟩ := h
  rw [← split_sum c, ← split_sum d (fun j => ‖v j‖^2), Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← hm b, part, part, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases he : c i = b
  · rw [if_pos he, if_pos he]
    let w := fun j => if d j = b then v j else 0
    have hg : ∑ j, A i j * v j = ∑ j, A i j * w j := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : d j = b
      · simp [w,hj]
      simp [hc i j (by rw [he]; exact Ne.symm hj)]
    have hw : ∑ j, ‖w j‖^2 = part d b (fun j => ‖v j‖^2) := by
      unfold part
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : d j = b <;> simp [w,hj]
    rw [hg, ← hw]
    exact cs _ _
  simp [he]

theorem Balanced.mul (h : Balanced A) (B : Tensor I) :
    mass (A * B) ≤ (1/2 : ℝ) * mass B := by
  unfold mass
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖^2), Finset.mul_sum]
  simp only [Matrix.mul_apply]
  exact sum_le_sum fun j _ => h.contract (fun i => B i j)

theorem close (A B : Tensor I) : ‖trace (Aᴴ * B)‖^2 ≤ mass A * mass B := by
  have h := cs (fun ij : I × I => star (A ij.1 ij.2)) (fun ij => B ij.1 ij.2)
  simp only [Fintype.sum_prod_type,norm_star] at h
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, mass]
  rw [Finset.sum_comm]
  exact h

end Distinctions.Observer.PartnerChange
