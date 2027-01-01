module

public import Distinctions.Physics.Tensor
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# What separated readers can learn from an exchange

Turn over the second pair of matrix indices. For a reader built from
local operations the resulting effect stays positive. The same index
exchange turns a swap into a rank-one positive test. This argument
also covers any effect passing the partial-transpose test.
-/

noncomputable section
namespace Distinctions.Observer.SeparatedRead

open Matrix
open scoped Kronecker ComplexOrder

abbrev Joint (I J : Type) := Matrix (I × J) (I × J) ℂ
abbrev Local (I : Type) := Matrix I I ℂ

variable {I J : Type}

/-- Partial transpose in the second lab. -/
def pt (E : Joint I J) : Joint I J :=
  Matrix.of fun i j => E (i.1,j.2) (j.1,i.2)

theorem involution (E : Joint I J) : pt (pt E) = E := rfl

theorem product (A : Local I) (B : Local J) : pt (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

variable [Fintype I] [Fintype J]

/-- Positive product leaves and arbitrary finite pooling of outcomes.
We need no completeness condition on the other outcomes of the test. -/
inductive Separated : Joint I J → Prop
  | zero : Separated 0
  | leaf {A : Local I} {B : Local J} :
      A.PosSemidef → B.PosSemidef → Separated (A ⊗ₖ B)
  | pool {E G : Joint I J} : Separated E → Separated G → Separated (E + G)

theorem Separated.positive {E : Joint I J} (h : Separated E) :
    E.PosSemidef ∧ (pt E).PosSemidef := by
  induction h with
  | zero => exact ⟨PosSemidef.zero,PosSemidef.zero⟩
  | leaf ha hb => exact ⟨Physics.psd_tensor ha hb, Physics.psd_tensor ha hb.transpose⟩
  | pool _ _ ih ig => exact ⟨ih.1.add ig.1,ih.2.add ig.2⟩

/-- An earlier local branch may have a different input dimension.
This allows extra registers and branch-dependent decisions. -/
theorem Separated.pull {E : Joint I J} (h : Separated E)
    {U V : Type} [Fintype U] [Fintype V] (X : Matrix I U ℂ) (Y : Matrix J V ℂ) :
    Separated ((X ⊗ₖ Y)ᴴ * E * (X ⊗ₖ Y)) := by
  induction h with
  | zero => simpa using (Separated.zero (I := U) (J := V))
  | @leaf A B ha hb =>
    have hxy : (X ⊗ₖ Y)ᴴ = Xᴴ ⊗ₖ Yᴴ := by ext i j; simp [mul_comm]
    rw [hxy,← mul_kronecker_mul,← mul_kronecker_mul]
    exact .leaf (ha.conjTranspose_mul_mul_same X) (hb.conjTranspose_mul_mul_same Y)
  | pool _ _ ih ig =>
    rw [Matrix.mul_add,Matrix.add_mul]
    exact ih.pool ig

theorem Separated.branches {L : Type} [Fintype L] (E : L → Joint I J)
    (h : ∀ i, Separated (E i)) : Separated (∑ i, E i) := by
  classical
  suffices ∀ s : Finset L, Separated (∑ i ∈ s, E i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).pool ih

/-- Partial transpose is its own adjoint for the trace pairing. -/
theorem pairing (E G : Joint I J) : (pt E * pt G).trace = (E * G).trace := by
  simp only [trace,diag_apply,mul_apply,Fintype.sum_prod_type,pt,of_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A positive partial transpose prices a transposed rank-one effect
by a nonnegative quadratic form. -/
theorem nonnegative {E : Joint I J} (h : (pt E).PosSemidef)
    {G : Joint I J} (v : I × J → ℂ)
    (hg : ∀ i j, pt G i j = v i * star (v j)) :
    0 ≤ (E * G).trace.re := by
  rw [← pairing]
  have he : (pt E * pt G).trace = star v ⬝ᵥ (pt E *ᵥ v) := by
    simp only [trace,diag_apply,mul_apply,hg,dotProduct,Pi.star_apply,mulVec,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact h.re_dotProduct_nonneg _

end Distinctions.Observer.SeparatedRead
