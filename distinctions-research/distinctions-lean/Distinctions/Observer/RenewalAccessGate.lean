module

public import Distinctions.Observer.RenewalAccess

@[expose] public section

/-!
# A controlled sign attains the access bound

Use the original embedding on the first branch. On the second
rotate it into its orthogonal complement. The middle operation
reflects the store on just the receiver's one component.
-/

noncomputable section
namespace Distinctions.Observer.AccessVisit

open Module Submodule
open scoped InnerProductSpace
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

abbrev Qubit := EuclideanSpace ℂ Bool
abbrev Joint (E : Type*) [NormedAddCommGroup E] := PiLp 2 fun _ : Bool => E

def attach (x : E) (c : Qubit) : Joint E := (WithLp.equiv 2 (Bool → E)).symm fun i => c i • x

theorem product : ProductForm (attach (E := E)) := by
  intro x y c d
  simp only [PiLp.inner_apply,Fintype.sum_bool]
  change ⟪c true • x,d true • y⟫_ℂ + ⟪c false • x,d false • y⟫_ℂ = _
  simp only [inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

def select (R : E ≃ₗᵢ[ℂ] E) : Joint E ≃ₗᵢ[ℂ] Joint E :=
  LinearIsometryEquiv.piLpCongrRight 2 (α := fun _ : Bool => E) (β := fun _ : Bool => E)
    (fun i => if i then R else LinearIsometryEquiv.refl ℂ E)

def phase (a : Bool) : Qubit ≃ₗᵢ[ℂ] Qubit :=
  if a then select (LinearIsometryEquiv.neg ℂ) else LinearIsometryEquiv.refl ℂ Qubit

theorem influence : ¬ ∃ z : ℂ, ∀ d, phase true d = z • phase false d := by
  rintro ⟨z,h⟩
  let w : Qubit := (WithLp.equiv 2 (Bool → ℂ)).symm fun _ => 1
  have u : (1:ℂ) = z * 1 := congrArg (fun x : Qubit => x false) (h w)
  have v : -(1:ℂ) = z * 1 := congrArg (fun x : Qubit => x true) (h w)
  exact (by norm_num : (1:ℂ) ≠ -1) (u.trans v.symm)

theorem action (R : E ≃ₗᵢ[ℂ] E) (x : E) (c : Qubit) (a : Bool)
    (hx : R x = if a then -x else x) :
    select R (attach x c) = attach x (phase a c) := by
  ext i
  cases i
  · cases a <;> rfl
  · cases a
    · change R (c true • x) = c true • x
      rw [map_smul,hx]
      rfl
    · change R (c true • x) = (-c true) • x
      rw [map_smul,hx,neg_smul]
      simp

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ S]

theorem sufficient (B : S →ₗᵢ[ℂ] E) (h : 2 * finrank ℂ S ≤ finrank ℂ E) :
    Visits B attach := by
  let T := LinearMap.range B.toLinearMap
  have he : finrank ℂ T = finrank ℂ S := LinearMap.finrank_range_of_inj B.injective
  have ht := T.finrank_add_finrank_orthogonal
  obtain ⟨W,hw⟩ := Borrow.fit (S := S) Tᗮ (by omega)
  obtain ⟨R,hr⟩ := Borrow.complete B W
  let L := fun a : Bool => if a then R else LinearIsometryEquiv.refl ℂ E
  refine ⟨L,L,phase,select T.reflection,influence,fun a x c => action _ _ _ _ ?_⟩
  cases a
  · exact reflection_mem_subspace_eq_self ⟨x,rfl⟩
  · change T.reflection (R (B x)) = -R (B x)
    rw [hr]
    exact reflection_mem_subspace_orthogonalComplement_eq_neg (hw _)

theorem criterion (B : S →ₗᵢ[ℂ] E) :
    Visits B attach ↔ 2 * finrank ℂ S ≤ finrank ℂ E :=
  ⟨necessary product,sufficient B⟩

end Distinctions.Observer.AccessVisit
