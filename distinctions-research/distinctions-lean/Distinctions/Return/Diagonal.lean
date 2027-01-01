module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Abel

@[expose] public section

open Matrix Module
open scoped Matrix

namespace Distinctions.Return

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Module.End
variable {𝕜 : Type} [RCLike 𝕜]

omit [DecidableEq ι] in
private theorem sub_basis {E I : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Fintype I] [DecidableEq I]
    (hn : finrank 𝕜 E = Fintype.card ι) (V : I → Submodule 𝕜 E)
    (ho : OrthogonalFamily 𝕜 (fun i => V i) (fun i => (V i).subtypeₗᵢ))
    (hi : DirectSum.IsInternal V) :
    ∃ v : OrthonormalBasis ι 𝕜 E, ∀ i, ∃ j, v i ∈ V j := by
  refine ⟨(hi.subordinateOrthonormalBasis hn ho).reindex (Fintype.equivFin ι).symm, ?_⟩
  intro i
  rw [OrthonormalBasis.reindex_apply]
  exact ⟨_, hi.subordinateOrthonormalBasis_subordinate hn (Fintype.equivFin ι i) ho⟩

omit [DecidableEq ι] in

/-- A common orthonormal basis for two commuting self-adjoint operators.
The joint eigenspaces need only be indexed over the finite individual spectra. -/
theorem joint_basis {E : Type} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (hn : finrank 𝕜 E = Fintype.card ι) (A B : End 𝕜 E)
    (ha : A.IsSymmetric) (hb : B.IsSymmetric) (hc : Commute A B) :
    ∃ v : OrthonormalBasis ι 𝕜 E, ∀ i,
      ∃ a b : 𝕜, A (v i) = a • v i ∧ B (v i) = b • v i := by
  classical
  let f : Eigenvalues B × Eigenvalues A → 𝕜 × 𝕜 := fun i => (i.1, i.2)
  have hf : Function.Injective f := by
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let V : Eigenvalues B × Eigenvalues A → Submodule 𝕜 E :=
    fun i => eigenspace A i.2 ⊓ eigenspace B i.1
  have ho : OrthogonalFamily 𝕜 (fun i => V i) (fun i => (V i).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun i j hij x hx y hy =>
      (ha.orthogonalFamily_eigenspace_inf_eigenspace hb).pairwise
        (i := f i) (j := f j) (hf.ne hij) hx y hy
  have hi : DirectSum.IsInternal V := by
    apply ho.isInternal_iff.mpr
    rw [Submodule.orthogonal_eq_bot_iff, eq_top_iff,
      ← ha.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hb hc]
    apply iSup_le
    intro a
    apply iSup_le
    intro b
    by_cases h₁ : eigenspace A a = ⊥
    · simp [h₁]
    by_cases h₂ : eigenspace B b = ⊥
    · simp [h₂]
    exact le_iSup V (⟨b, h₂⟩, ⟨a, h₁⟩)
  obtain ⟨v, hv⟩ := sub_basis hn V ho hi
  use v
  intro i
  obtain ⟨j, h⟩ := hv i
  exact ⟨j.2.val, j.1.val, mem_eigenspace_iff.mp h.1, mem_eigenspace_iff.mp h.2⟩

/-- A normal complex matrix has a complete orthonormal family of eigenvectors. -/
theorem normal_basis (W : Matrix ι ι ℂ) (hw : Wᴴ * W = W * Wᴴ) :
    ∃ v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι), ∀ i, ∃ z : ℂ,
      toEuclideanLin W (v i) = z • v i := by
  let A := W + Wᴴ
  let B := Complex.I • (W - Wᴴ)
  have ha : A.IsHermitian := by simp [A, Matrix.IsHermitian, add_comm]
  have hb : B.IsHermitian := by
    simp [B, Matrix.IsHermitian, Complex.star_def, ← smul_neg]
  have hc : Commute A B := by
    change (W + Wᴴ) * (Complex.I • (W - Wᴴ)) = (Complex.I • (W - Wᴴ)) * (W + Wᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, hw]
    abel_nf
  have hc' : Commute (toEuclideanLin A) (toEuclideanLin B) := by
    rw [toEuclideanLin_eq_toLin]
    exact hc.map (toLinAlgEquiv (PiLp.basisFun 2 ℂ ι))
  obtain ⟨v, hv⟩ := joint_basis finrank_euclideanSpace _ _ (isHermitian_iff_isSymmetric.mp ha)
    (isHermitian_iff_isSymmetric.mp hb) hc'
  refine ⟨v, fun i => ?_⟩
  obtain ⟨a, b, h₁, h₂⟩ := hv i
  have hW : W = (2 : ℂ)⁻¹ • (A - Complex.I • B) := by
    unfold A B
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_add_sub_cancel,
      ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
  refine ⟨(2 : ℂ)⁻¹ * (a - Complex.I * b), ?_⟩
  rw [hW, map_smul, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h₁, h₂, smul_smul, ← sub_smul, smul_smul]

/-- Unitary spectral decomposition, including the modulus of every phase. -/
theorem unitary_diagonal (W : Matrix ι ι ℂ) (hw : Wᴴ * W = 1) :
    ∃ (U : Matrix ι ι ℂ) (z : ι → ℂ), Uᴴ * U = 1 ∧ (∀ i, ‖z i‖ = 1) ∧
      W = U * diagonal z * Uᴴ := by
  obtain ⟨v, hv⟩ := normal_basis W (hw.trans (mul_eq_one_comm.mp hw).symm)
  choose z hz using hv
  let U := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix v.toBasis
  have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp
    ((EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary v)
  have he : W * U = U * diagonal z := by
    ext i j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrArg (fun x : EuclideanSpace ℂ ι => x i) (hz j)
  refine ⟨U, z, hu, fun i => ?_, ?_⟩
  · have hd : (diagonal z)ᴴ * diagonal z = 1 := by
      have hx : (W * U)ᴴ * (W * U) = 1 := by
        rw [conjTranspose_mul, ← mul_assoc, mul_assoc Uᴴ, hw, mul_one, hu]
      rwa [he, conjTranspose_mul, ← mul_assoc, mul_assoc (diagonal z)ᴴ, hu, mul_one] at hx
    have h := congrArg (fun M : Matrix ι ι ℂ => ‖M i i‖) hd
    simp [Matrix.mul_diagonal, norm_mul] at h
    nlinarith [norm_nonneg (z i)]
  · rw [← he, mul_assoc, mul_eq_one_comm.mp hu, mul_one]

end Distinctions.Return

