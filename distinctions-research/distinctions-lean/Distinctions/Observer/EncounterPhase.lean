module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Phase visits in a common frame

The subspaces can differ at every visit. They are the ready
subspaces pulled back before the intervening work-blind motions.
The common invisible space is their orthogonal complement.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Module Submodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

def proj (K : Submodule ℂ E) : E →ₗ[ℂ] E := K.subtype ∘ₗ K.orthogonalProjection.toLinearMap

def phase (z : ℂ) (K : Submodule ℂ E) : E →ₗ[ℂ] E := z • proj K + proj Kᗮ

theorem eval (z : ℂ) (K : Submodule ℂ E) (x : E) :
    phase z K x = z • proj K x + proj Kᗮ x := rfl

theorem orth (K : Submodule ℂ E) (x y : E) :
    ⟪proj K x,proj Kᗮ y⟫_ℂ = 0 :=
  (mem_orthogonal K _).mp (Kᗮ.orthogonalProjection y).property _ (K.orthogonalProjection x).property

theorem pythagoras (K : Submodule ℂ E) (x : E) :
    ‖x‖^2 = ‖proj K x‖^2 + ‖proj Kᗮ x‖^2 := norm_sq_eq_add_norm_sq_projection x K

theorem shrink (K : Submodule ℂ E) (x : E) : ‖proj K x‖ ≤ ‖x‖ := by
  nlinarith [pythagoras K x,sq_nonneg ‖proj Kᗮ x‖,norm_nonneg x]

theorem phase_norm {z : ℂ} (hz : ‖z‖ = 1) (K : Submodule ℂ E) (x : E) :
    ‖phase z K x‖ = ‖x‖ := by
  have he : ⟪z • proj K x,proj Kᗮ x⟫_ℂ = 0 := by rw [inner_smul_left,orth,mul_zero]
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he
  simp only [← sq,norm_smul,hz,one_mul] at e
  rw [← pythagoras,← eval] at e
  nlinarith [norm_nonneg (phase z K x),norm_nonneg x]

theorem blind {K : Submodule ℂ E} {x : E} (hx : x ∈ Kᗮ) (z : ℂ) : phase z K x = x := by
  have a : proj K x = 0 := congrArg K.subtype (orthogonalProjection_eq_zero_iff.mpr hx)
  have b : proj K x + proj Kᗮ x = x := K.orthogonalProjection_add_orthogonalProjection_orthogonal x
  rw [eval,a,smul_zero,zero_add]
  rwa [a,zero_add] at b

def run (z : ℂ) : List (Submodule ℂ E) → E →ₗ[ℂ] E
  | [] => LinearMap.id
  | K :: t => run z t ∘ₗ phase z K

def invisible : List (Submodule ℂ E) → Submodule ℂ E
  | [] => ⊤
  | K :: t => Kᗮ ⊓ invisible t

theorem run_norm {z : ℂ} (hz : ‖z‖ = 1) (l : List (Submodule ℂ E)) (x : E) :
    ‖run z l x‖ = ‖x‖ := by
  induction l generalizing x with
  | nil => rfl
  | cons K l ih => rw [run,LinearMap.comp_apply,ih,phase_norm hz]

theorem fixed (z : ℂ) (l : List (Submodule ℂ E)) (x : E) (hx : x ∈ invisible l) :
    run z l x = x := by
  induction l with
  | nil => rfl
  | cons K l ih =>
    rw [invisible,mem_inf] at hx
    rw [run,LinearMap.comp_apply,blind hx.1,ih hx.2]

theorem dimension (l : List (Submodule ℂ E)) (a : ℕ) (ha : ∀ K ∈ l, finrank ℂ K ≤ a) :
    finrank ℂ E ≤ finrank ℂ (invisible l) + l.length * a := by
  induction l with
  | nil => simp [invisible]
  | cons K l ih =>
    rw [invisible,List.length_cons,Nat.succ_mul]
    have e := (Kᗮ).finrank_sup_add_finrank_inf_eq (invisible l)
    have h := (Kᗮ ⊔ invisible l).finrank_le
    have := K.finrank_add_finrank_orthogonal
    have f := ha K (by simp)
    have g := ih fun i hi => ha i (List.mem_cons_of_mem _ hi)
    omega

end Distinctions.Observer.Encounter
