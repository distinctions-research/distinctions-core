module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A fixed subspace constrains an unobserved trace

Split the identity into two orthogonal projections. Cycle the
rectangular maps under the trace. Only the compression on the
orthogonal complement needs an estimate. No common eigenbasis
of the visits is required.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Module LinearMap Submodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem trace_norm (f : E →ₗ[ℂ] E) (h : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖trace ℂ E f‖ ≤ finrank ℂ E := by
  let b := stdOrthonormalBasis ℂ E
  rw [trace_eq_matrix_trace ℂ b.toBasis f,Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (finrank ℂ E), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Matrix.diag_apply,toMatrix_apply,b.coe_toBasis,b.coe_toBasis_repr_apply,
        b.repr_apply_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      simpa [b.norm_eq_one] using h (b i)
    _ = _ := by simp

def part (f : E →ₗ[ℂ] E) (K : Submodule ℂ E) : E →ₗ[ℂ] E :=
  (f ∘ₗ K.subtype) ∘ₗ K.orthogonalProjection.toLinearMap

theorem trace_part (f : E →ₗ[ℂ] E) (K : Submodule ℂ E) (h : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖trace ℂ E (part f K)‖ ≤ finrank ℂ K := by
  rw [part,trace_comp_comm']
  apply trace_norm
  intro x
  exact (K.orthogonalProjection.le_of_opNorm_le K.orthogonalProjection_norm_le (f x)).trans
    (by simpa using h x)

theorem trace_fixed (f : E →ₗ[ℂ] E) (K : Submodule ℂ E)
    (h : ∀ x, ‖f x‖ ≤ ‖x‖) (fixed : ∀ x ∈ K, f x = x) :
    ‖trace ℂ E f - (finrank ℂ K : ℂ)‖ ≤ (finrank ℂ E : ℝ) - finrank ℂ K := by
  have split : part f K + part f Kᗮ = f := by
    apply LinearMap.ext
    intro x
    change f (K.orthogonalProjection x) + f (Kᗮ.orthogonalProjection x) = f x
    rw [← map_add,orthogonalProjection_add_orthogonalProjection_orthogonal]
  have ft : trace ℂ E (part f K) = (finrank ℂ K : ℂ) := by
    rw [part,trace_comp_comm']
    have eq : K.orthogonalProjection.toLinearMap ∘ₗ (f ∘ₗ K.subtype) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change K.orthogonalProjection (f x) = x
      rw [fixed _ x.property,orthogonalProjection_mem_subspace_eq_self]
    rw [eq,trace_id]
  have eq := congrArg (trace ℂ E) split
  rw [map_add,ft] at eq
  rw [← eq,add_sub_cancel_left]
  have dim : (finrank ℂ K : ℝ) + finrank ℂ Kᗮ = finrank ℂ E := by
    exact_mod_cast K.finrank_add_finrank_orthogonal
  linarith [trace_part f Kᗮ h]

theorem trace_disk (f : E →ₗ[ℂ] E) (K : Submodule ℂ E)
    (h : ∀ x, ‖f x‖ ≤ ‖x‖) (fixed : ∀ x ∈ K, f x = x) {d : ℕ}
    (hd : d ≤ finrank ℂ K) :
    ‖trace ℂ E f - (d : ℂ)‖ ≤ (finrank ℂ E : ℝ) - d := by
  have he : ‖(finrank ℂ K : ℂ) - (d : ℂ)‖ = (finrank ℂ K : ℝ) - d := by
    rw [← Nat.cast_sub hd,Complex.norm_natCast,Nat.cast_sub hd]
  have ht := norm_add_le (trace ℂ E f - (finrank ℂ K : ℂ)) ((finrank ℂ K : ℂ) - (d : ℂ))
  rw [sub_add_sub_cancel] at ht
  linarith [trace_fixed f K h fixed]

end Distinctions.Observer.Encounter
