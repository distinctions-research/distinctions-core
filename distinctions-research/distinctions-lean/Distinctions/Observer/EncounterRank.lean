module

public import Distinctions.Observer.EncounterFive
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# The exact price of five quarter-turns

Each vector in the common intersection is counted five times.
Every other independent direction contributes once. At rank one
quarter per visit, the intersection occupies exactly one sixteenth.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Module Submodule Complex LinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
variable {H A B C D F : Submodule ℂ E}

def residual (H A B C D F : Submodule ℂ E) : E →ₗ[ℂ] E :=
  proj A + proj B + proj C + proj D + proj F - (LinearMap.id + (4:ℂ) • proj H)

theorem cycle (H A B C D F : Submodule ℂ E) :
    residual H B C D F A = residual H A B C D F := by
  unfold residual
  abel

theorem unchanged (p : Perfect A B C D F) (m : Meet H A B C D F) (x : E) :
    residual H A B C D F (turn A x) = residual H A B C D F x := by
  have zero : residual H A B C D F (proj A x) = 0 := by
    obtain ⟨b,c,d,f⟩ := first p m (in_space A x)
    simp only [residual,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,proj_of_mem (in_space A x),b,c,d,f]
    module
  rw [expand,map_add,map_smul,zero,smul_zero,add_zero]

theorem balance (p : Perfect A B C D F) (m : Meet H A B C D F) :
    proj A + proj B + proj C + proj D + proj F = LinearMap.id + (4:ℂ) • proj H := by
  apply sub_eq_zero.mp
  change residual H A B C D F = 0
  have b := unchanged p.rotate m.rotate
  have c := unchanged p.rotate.rotate m.rotate.rotate
  have d := unchanged p.rotate.rotate.rotate m.rotate.rotate.rotate
  have f := unchanged p.rotate.rotate.rotate.rotate m.rotate.rotate.rotate.rotate
  rw [cycle] at b
  rw [cycle,cycle] at c
  rw [cycle,cycle,cycle] at d
  rw [cycle,cycle,cycle,cycle] at f
  apply LinearMap.ext
  intro x
  have e := congrArg (residual H A B C D F) (p x)
  rw [f,d,c,b,unchanged p m,map_smul] at e
  have ne : I-1 ≠ 0 := by
    intro hz
    have := congrArg Complex.im hz
    simp at this
  apply smul_right_injective E ne
  change (I-1) • residual H A B C D F x = (I-1) • (0 : E)
  rw [smul_zero,sub_smul,one_smul,← e,sub_self]

theorem rank_trace (A : Submodule ℂ E) : trace ℂ E (proj A) = (finrank ℂ A:ℂ) := by
  rw [proj,trace_comp_comm']
  have e : A.orthogonalProjection.toLinearMap ∘ₗ A.subtype = LinearMap.id := by
    apply LinearMap.ext
    exact fun x => orthogonalProjection_mem_subspace_eq_self x
  rw [e,trace_id]

theorem rank_sum (p : Perfect A B C D F) (m : Meet H A B C D F) :
    finrank ℂ A + finrank ℂ B + finrank ℂ C + finrank ℂ D + finrank ℂ F =
      finrank ℂ E + 4 * finrank ℂ H := by
  have e := congrArg (trace ℂ E) (balance p m)
  simp only [map_add,map_smul,smul_eq_mul,trace_id,rank_trace] at e
  exact_mod_cast e

theorem sixteenth (p : Perfect A B C D F)
    (a : 4 * finrank ℂ A = finrank ℂ E) (b : 4 * finrank ℂ B = finrank ℂ E)
    (c : 4 * finrank ℂ C = finrank ℂ E) (d : 4 * finrank ℂ D = finrank ℂ E)
    (f : 4 * finrank ℂ F = finrank ℂ E) :
    16 * finrank ℂ ↥(A ⊓ (B ⊓ (C ⊓ (D ⊓ F))) : Submodule ℂ E) = finrank ℂ E := by
  have m : Meet (A ⊓ (B ⊓ (C ⊓ (D ⊓ F)))) A B C D F := fun _ => Iff.rfl
  have := rank_sum p m
  omega

end Distinctions.Observer.Encounter
