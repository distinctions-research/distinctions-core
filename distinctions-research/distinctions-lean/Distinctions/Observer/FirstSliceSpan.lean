module

public import Distinctions.Observer.FirstSlice

@[expose] public section

/-!
# The same isometry transports every history

For a matrix whose columns are the slices, its range is their linear
span. The map below intertwines the two writes on all superpositions
of histories and private labels, including dependent columns.
-/

noncomputable section
namespace Distinctions.Observer.FirstSlice

open Matrix
open scoped Matrix ComplexInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J]

theorem transport {A B : Matrix I J ℂ} (he : Aᴴ*A = Bᴴ*B) (hz : Aᴴ*B = 0) :
    ∃ Q : Matrix I I ℂ, Q*A = B ∧ Qᴴ*B = A ∧ Q*Qᴴ*Q = Q := by
  obtain ⟨n,hn⟩ : ∃ n, A.rank = n := ⟨_,rfl⟩
  obtain ⟨U,V,W,h₀,h₁,_,ha,hb,_⟩ :=
    factor (L := Fin n) he hz ((Fintype.card_fin n).trans hn.symm)
  refine ⟨V*Uᴴ,?_,?_,?_⟩
  · rw [ha,hb,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,h₀,Matrix.one_mul]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,ha,hb,Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ V,h₁,Matrix.one_mul]
  · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      Matrix.mul_assoc U,← Matrix.mul_assoc Vᴴ V,h₁,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc V Uᴴ,h₀,Matrix.mul_one]

variable [DecidableEq J]

private theorem same_norm {A B : Matrix I J ℂ} (he : Aᴴ*A = Bᴴ*B)
    (x : EuclideanSpace ℂ J) : ‖A.toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
  let X : Matrix J Unit ℂ := Matrix.of fun i _ => x i
  have h : (A*X)ᴴ*(A*X) = (B*X)ᴴ*(B*X) := by
    rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc Xᴴ Bᴴ,
      ← Matrix.mul_assoc Aᴴ A,← Matrix.mul_assoc Bᴴ B,he]
  have hi : ⟪A.toEuclideanLin x,A.toEuclideanLin x⟫ = ⟪B.toEuclideanLin x,B.toEuclideanLin x⟫ :=
    (inner_matrix_col_col (A*X) (A*X) () ()).trans
      ((congrArg (fun M : Matrix Unit Unit ℂ => M () ()) h).trans
        (inner_matrix_col_col (B*X) (B*X) () ()).symm)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ,hi]

theorem isometry {A B : Matrix I J ℂ} (he : Aᴴ*A = Bᴴ*B) (hz : Aᴴ*B = 0) :
    ∃ e : LinearMap.range A.toEuclideanLin ≃ₗᵢ[ℂ] LinearMap.range B.toEuclideanLin,
      ∀ x, e (A.toEuclideanLin.rangeRestrict x) = B.toEuclideanLin.rangeRestrict x := by
  classical
  obtain ⟨Q,hQ,_,_⟩ := transport he hz
  let S := LinearMap.range A.toEuclideanLin
  let T := LinearMap.range B.toEuclideanLin
  have step (x : EuclideanSpace ℂ J) :
      Q.toEuclideanLin (A.toEuclideanLin x) = B.toEuclideanLin x := by
    rw [toEuclideanLin_apply,toEuclideanLin_apply,toEuclideanLin_apply]
    simp only [Equiv.apply_symm_apply,mulVec_mulVec,hQ]
  let F : S →ₗ[ℂ] T := (Q.toEuclideanLin.comp S.subtype).codRestrict T (by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,(step x).symm⟩)
  have ht (x : EuclideanSpace ℂ J) :
      F (A.toEuclideanLin.rangeRestrict x) = B.toEuclideanLin.rangeRestrict x :=
    Subtype.ext (step x)
  let G : S →ₗᵢ[ℂ] T := ⟨F,by
    rintro ⟨_,x,rfl⟩
    change ‖Q.toEuclideanLin (A.toEuclideanLin x)‖ = ‖A.toEuclideanLin x‖
    rw [step,same_norm he]⟩
  have hg : Function.Surjective G := by
    rintro ⟨_,x,rfl⟩
    exact ⟨A.toEuclideanLin.rangeRestrict x,ht x⟩
  exact ⟨LinearIsometryEquiv.ofSurjective G hg,ht⟩

end Distinctions.Observer.FirstSlice
