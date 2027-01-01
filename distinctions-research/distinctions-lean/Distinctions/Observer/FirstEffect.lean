module

public import Distinctions.Observer.FirstDecisionSite
public import Distinctions.Physics.Tensor

@[expose] public section

/-!
# Changing the coordinates of a common reader

Rotate both the word and the decision effect while leaving the private
register fixed. A reset that commutes with this basis change contributes
the same error before and after it, separately for every Kraus branch.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open Matrix FirstDecision FirstCorner FiniteMatrixQuantum
open scoped ComplexOrder Kronecker

variable {K : Type} [Fintype K] [DecidableEq K]

def readIn (D : Box) (E : Op (Word × K)) : Op (Word × K) :=
  (D ⊗ₖ (1 : Op K)) * E * (D ⊗ₖ (1 : Op K))ᴴ

variable {D : Box}

private theorem lifted (h : Dᴴ*D = 1) :
    (D ⊗ₖ (1 : Op K))ᴴ * (D ⊗ₖ (1 : Op K)) = 1 := by
  rw [Physics.adjoint_tensor,conjTranspose_one,← mul_kronecker_mul,h,
    Matrix.one_mul,one_kronecker_one]

theorem read_sub (h : Dᴴ*D = 1) (E : Op (Word × K)) :
    readIn D (1-E) = 1 - readIn D E := by
  rw [readIn,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    mul_eq_one_comm.mp (lifted (K := K) h),readIn]

theorem read_valid {E : Op (Word × K)} (h : Dᴴ*D = 1)
    (he : E.PosSemidef) (hc : (1-E).PosSemidef) :
    (readIn D E).PosSemidef ∧ (1-readIn D E).PosSemidef := by
  rw [← read_sub h]
  exact ⟨he.mul_mul_conjTranspose_same _,hc.mul_mul_conjTranspose_same _⟩

theorem read_cost (h : Dᴴ*D = 1) (E : Op (Word × K)) (x : Word × K → ℂ) :
    cost (readIn D E) ((D ⊗ₖ (1 : Op K)) *ᵥ x) = cost E x := by
  let M := D ⊗ₖ (1 : Op K)
  have hu : Mᴴ*M = 1 := lifted h
  have he : Mᴴ * readIn D E * M = E := by
    change Mᴴ * (M * E * Mᴴ) * M = E
    rw [Matrix.mul_assoc,Matrix.mul_assoc (M*E),hu,Matrix.mul_one,
      ← Matrix.mul_assoc,hu,Matrix.one_mul]
  have ht : cost (readIn D E) (M *ᵥ x) = cost (Mᴴ * readIn D E * M) x := by
    simp only [cost,star_mulVec,dotProduct_mulVec,vecMul_vecMul]
  exact ht.trans (congrArg (fun G => cost G x) he)

theorem read_branch {P Q : Box} (h : P * D = D * Q) (X : Matrix Word K ℂ) :
    branch P (D * X) = (D ⊗ₖ (1 : Op K)) *ᵥ branch Q X := by
  funext ⟨i,k⟩
  simp only [branch]
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc]
  rw [mulVec,dotProduct,Fintype.sum_prod_type]
  simp [branch,mul_apply,mul_ite,ite_mul,kroneckerMap_apply,one_apply]

theorem read_fixed (h : Dᴴ*D = 1) (ha : ∀ i, A i * D = D * A i)
    (E : Op (Word × K)) (X : Matrix Word K ℂ) :
    loss (readIn D E) (D*X) false = loss E X false := by
  unfold loss
  apply Finset.sum_congr rfl
  intro i _
  change cost (readIn D E) (branch (A i) (D*X)) = cost E (branch (A i) X)
  rw [read_branch (ha i),read_cost h]

end Distinctions.Observer.FirstRows
