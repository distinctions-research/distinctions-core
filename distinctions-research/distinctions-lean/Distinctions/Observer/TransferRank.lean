module

public import Distinctions.Observer.PartnerChangeCycles
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# The rank cost of a coherent trace

Factoring a projector through its image computes its trace even when
the projector is oblique. To bound the trace of an arbitrary matrix,
use the orthogonal projector onto its range in Hilbert–Schmidt
Cauchy–Schwarz. This argument also covers rank zero.
-/

noncomputable section
namespace Distinctions.Observer.Transfer

open Matrix Module
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem split_trace {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (v : Basis I ℂ V) (a : W →ₗ[ℂ] V) (b : V →ₗ[ℂ] W)
    (h : b.comp a = LinearMap.id) :
    (LinearMap.toMatrix v v (a.comp b)).trace = (finrank ℂ W : ℂ) := by
  let w := finBasis ℂ W
  rw [LinearMap.toMatrix_comp v w v,trace_mul_comm,← LinearMap.toMatrix_comp w v w,
    h,LinearMap.toMatrix_id,trace_one,Fintype.card_fin]

theorem rank_projector {P : Matrix I I ℂ} (hp : P * P = P) :
    (P.rank : ℝ) = P.trace.re := by
  let v := Pi.basisFun ℂ I
  let f := Matrix.toLin v v P
  let K := LinearMap.range f
  have he : f.rangeRestrict.comp K.subtype = LinearMap.id := by
    have h : f.comp f = f := by
      unfold f
      rw [← Matrix.toLin_mul,hp]
    apply LinearMap.ext
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    exact DFunLike.congr_fun h x
  have ht := split_trace v K.subtype f.rangeRestrict he
  change (LinearMap.toMatrix v v (Matrix.toLin v v P)).trace = (finrank ℂ K : ℂ) at ht
  rw [LinearMap.toMatrix_toLin] at ht
  rw [Matrix.rank_eq_finrank_range_toLin P v v,ht,Complex.natCast_re]

omit [DecidableEq I] in
private theorem gram (M : Matrix I I ℂ) :
    PartnerChange.mass M = (Mᴴ * M).trace.re := by
  rw [← PartnerChange.mass_trace,Complex.ofReal_re]

theorem rank_trace (M : Matrix I I ℂ) :
    ‖M.trace‖^2 ≤ (M.rank : ℝ) * (Mᴴ * M).trace.re := by
  let v := PiLp.basisFun 2 ℂ I
  let f := Matrix.toEuclideanLin M
  let K := LinearMap.range f
  let b : EuclideanSpace ℂ I →ₗ[ℂ] K := K.orthogonalProjection.toLinearMap
  let p := K.subtype.comp b
  let P := LinearMap.toMatrix v v p
  have he : b.comp K.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact K.orthogonalProjection_mem_subspace_eq_self x
  have ht : P.trace = (M.rank : ℂ) := by
    rw [Matrix.rank_eq_finrank_range_toLin M v v]
    exact split_trace v K.subtype b he
  have hid : P * P = P := by
    unfold P p
    rw [← LinearMap.toMatrix_comp v v v, LinearMap.comp_assoc, ← LinearMap.comp_assoc b,
      he, LinearMap.id_comp]
  have had : Pᴴ = P := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin_eq_toLin]
    change LinearMap.adjoint (Matrix.toLin v v (LinearMap.toMatrix v v p)) =
      Matrix.toLin v v (LinearMap.toMatrix v v p)
    rw [Matrix.toLin_toMatrix]
    exact ((LinearMap.eq_adjoint_iff p p).mpr K.orthogonalProjection_isSymmetric).symm
  have hm : P * M = M := by
    apply (Matrix.toLin v v).injective
    rw [Matrix.toLin_mul v v v]
    unfold P
    rw [Matrix.toLin_toMatrix]
    apply LinearMap.ext
    intro x
    exact congrArg K.subtype (DFunLike.congr_fun he (f.rangeRestrict x))
  have h := PartnerChange.close P M
  rw [gram,gram,had,hm,hid,ht,Complex.natCast_re] at h
  exact h

end Distinctions.Observer.Transfer
