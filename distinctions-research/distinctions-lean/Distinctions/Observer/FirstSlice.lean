module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# A single coordinate space for the slices of two writes

Read the row as the damaged pair and the column as a history together
with a private basis label. Joint erasure makes the two column Gram
matrices equal and their cross Gram matrix zero. Orthonormalizing the
first family then gives coefficients that work for the second one too.
-/

noncomputable section
namespace Distinctions.Observer.FirstSlice

open Matrix Module
open scoped Matrix ComplexOrder ComplexInnerProductSpace

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L] [DecidableEq L]

theorem ranks {A B : Matrix I J ℂ} (he : Aᴴ * A = Bᴴ * B) (hz : Aᴴ * B = 0) :
    A.rank = B.rank ∧ 2 * A.rank ≤ Fintype.card I := by
  have hr : A.rank = B.rank := by
    rw [← rank_conjTranspose_mul_self A,← rank_conjTranspose_mul_self B,he]
  have h := rank_add_rank_le_card_of_mul_eq_zero hz
  rw [rank_conjTranspose,← hr] at h
  exact ⟨hr,by omega⟩

private theorem column_inner {X Y : Type} (A : Matrix I X ℂ) (B : Matrix I Y ℂ)
    (i : X) (j : Y) :
    ⟪(WithLp.equiv 2 (I → ℂ)).symm (Aᵀ i),(WithLp.equiv 2 (I → ℂ)).symm (Bᵀ j)⟫ =
      (Aᴴ * B) i j := by
  simp_rw [EuclideanSpace.inner_piLp_equiv_symm,Matrix.mul_apply',
    Matrix.conjTranspose_apply,dotProduct_comm,Pi.star_def]
  rfl

private theorem orthogonalize (A : Matrix I J ℂ) (hr : Fintype.card L = A.rank) :
    ∃ C : Matrix J L ℂ, (A*C)ᴴ*(A*C) = 1 ∧ (Aᴴ*(A*C))*((A*C)ᴴ*A) = Aᴴ*A := by
  classical
  let S := LinearMap.range A.toEuclideanLin
  have hS : finrank ℂ S = Fintype.card L := by
    rw [hr,Matrix.rank_eq_finrank_range_toLin A (PiLp.basisFun 2 ℂ I) (PiLp.basisFun 2 ℂ J)]
    rfl
  let b : OrthonormalBasis L ℂ S := (stdOrthonormalBasis ℂ S).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin,hS]))
  choose u hu using fun i : L => (show ∃ x, A.toEuclideanLin x = (b i).val from (b i).property)
  let C : Matrix J L ℂ := Matrix.of fun j i => u i j
  let col (j : J) : S := ⟨(WithLp.equiv 2 (I → ℂ)).symm (Aᵀ j),
    (WithLp.equiv 2 (J → ℂ)).symm (Pi.single j 1),by
      rw [toEuclideanLin_apply_piLp_equiv_symm,mulVec_single_one]⟩
  have a (j : J) : (col j).val = (WithLp.equiv 2 (I → ℂ)).symm (Aᵀ j) := rfl
  have c (i : L) : (b i).val = (WithLp.equiv 2 (I → ℂ)).symm ((A*C)ᵀ i) := by
    rw [← hu i,toEuclideanLin_apply]
    rfl
  refine ⟨C,?_,?_⟩
  · ext i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [Submodule.coe_inner,c,c,inner_matrix_col_col] at h
    simpa only [Matrix.one_apply] using h
  · ext i j
    have h := b.sum_inner_mul_inner (col i) (col j)
    simp only [Submodule.coe_inner,a,c,column_inner] at h
    rw [Matrix.mul_apply]
    exact h

/-- U and V are orthogonal isometries on the same L. The coordinate
array W is independent of the logical letter. -/
theorem factor {A B : Matrix I J ℂ} (he : Aᴴ*A = Bᴴ*B) (hz : Aᴴ*B = 0)
    (hr : Fintype.card L = A.rank) :
    ∃ (U V : Matrix I L ℂ) (W : Matrix L J ℂ),
      Uᴴ*U = 1 ∧ Vᴴ*V = 1 ∧ Uᴴ*V = 0 ∧ A = U*W ∧ B = V*W ∧ Wᴴ*W = Aᴴ*A := by
  classical
  obtain ⟨C,hc,h⟩ := orthogonalize A hr
  let W := (A*C)ᴴ * A
  have zero : Aᴴ*A * (1-C*W) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ A,h,sub_self]
  refine ⟨A*C,B*C,W,hc,?_,?_,?_,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ B,← he]
    rwa [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A] at hc
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ B,hz,Matrix.zero_mul,
      Matrix.mul_zero]
  · have ha := (conjTranspose_mul_self_mul_eq_zero A _).mp zero
    rwa [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at ha
  · rw [he] at zero
    have hb := (conjTranspose_mul_self_mul_eq_zero B _).mp zero
    rwa [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at hb
  · unfold W
    rw [conjTranspose_mul,conjTranspose_conjTranspose,h]

abbrev Pair := Bool × Bool

theorem rank_two {A B : Matrix Pair J ℂ} (he : Aᴴ*A = Bᴴ*B) (hz : Aᴴ*B = 0) :
    A.rank = B.rank ∧ A.rank ≤ 2 := by
  obtain ⟨h,h'⟩ := ranks he hz
  simp only [Pair,Fintype.card_prod,Fintype.card_bool] at h'
  exact ⟨h,by omega⟩

theorem qubit {A B : Matrix Pair J ℂ} (he : Aᴴ*A = Bᴴ*B) (hz : Aᴴ*B = 0)
    (hr : A.rank = 2) :
    ∃ (U V : Matrix Pair Bool ℂ) (W : Matrix Bool J ℂ),
      Uᴴ*U = 1 ∧ Vᴴ*V = 1 ∧ Uᴴ*V = 0 ∧ A = U*W ∧ B = V*W ∧ Wᴴ*W = Aᴴ*A :=
  factor he hz (Fintype.card_bool.trans hr.symm)

end Distinctions.Observer.FirstSlice
