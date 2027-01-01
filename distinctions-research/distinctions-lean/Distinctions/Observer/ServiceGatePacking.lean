module

public import Distinctions.Observer.ServiceGateSharing

@[expose] public section

/-!
# Reserving private space for a sharing gate

A parent at a given service age uses one private slot for each ordered
pair of child letters. All ages can be packed together by using a parent
index that includes the age. The decoder acts on the private memory
alone, with the same map for every public letter.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate

open Module
open scoped InnerProductSpace

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]

/-- Label a whole subspace by a prescribed finite set. -/
def coordinates (ι : Type*) [Fintype ι] (T : Submodule ℂ M)
    (size : Fintype.card ι = finrank ℂ T) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] T :=
  ((stdOrthonormalBasis ℂ T).reindex (Fintype.equivFinOfCardEq size).symm).repr.symm

/-- Fill a part of a specified reserve with orthonormal columns. -/
theorem reserve (ι : Type*) [Fintype ι] (B : Submodule ℂ M)
    (room : Fintype.card ι ≤ finrank ℂ B) :
    ∃ J : EuclideanSpace ℂ ι →ₗᵢ[ℂ] M, ∀ v, J v ∈ B := by
  let j := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb room)
  let b := stdOrthonormalBasis ℂ B
  let T := Submodule.span ℂ (Set.range (b ∘ j))
  have size : Fintype.card ι = finrank ℂ T :=
    (finrank_eq_card_basis (Basis.span (b.orthonormal.linearIndependent.comp j j.injective))).symm
  let f := T.subtypeₗᵢ.comp (coordinates ι T size).toLinearIsometry
  exact ⟨B.subtypeₗᵢ.comp f, fun x => (f x).property⟩


variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    {S O A D : Submodule ℂ (Wire I M)}
    {Θ : Wire I M ≃ₗᵢ⋆[ℂ] Wire I M} {F : Wire I M ≃ₗᵢ[ℂ] Wire I M}

omit [DecidableEq I] [FiniteDimensional ℂ M] in
/-- It suffices to check the sector condition on the reserved memory. -/
theorem route_sector {B : Submodule ℂ M}
    (sector : ∀ z : Wire I M, (∀ b, z b ∈ B) → z ∈ A)
    (J : EuclideanSpace ℂ (K × I × I) →ₗᵢ[ℂ] M) (inside : ∀ w, J w ∈ B) :
    ∀ v, route J v ∈ A :=
  fun v => sector _ fun b => inside (privateSlice v b)

/-- The rank count gives coordinates for all occupied columns. When
the parent and arrival axes have a prescribed physical interpretation,
`sharing_gate` accepts the corresponding identification directly.
A dimension equality alone does not single out those axes. -/
theorem packed_gate (K : Type*) [Fintype K] (B : Submodule ℂ M)
    (size : Fintype.card K * Fintype.card I = finrank ℂ S)
    (room : Fintype.card K * Fintype.card I ^ 2 ≤ finrank ℂ B)
    (sector : ∀ z : Wire I M, (∀ b, z b ∈ B) → z ∈ A)
    (ht : Function.Involutive Θ) (hf : ∀ x, Θ (F (Θ (F x))) = x)
    (ho : ∀ x ∈ O, Θ (F x) ∈ O) (ha : A ≤ Oᗮ)
    (hr : ∀ x ∈ A, Θ x ∈ (O ⊔ A)ᗮ)
    (hd : D ≤ O) (hi : D ≤ S) (hp : S ≤ D ⊔ A)
    (hrev : ∀ y ∈ D, Θ (F y) ∈ Dᗮ) :
    ∃ (e : Input K I ≃ₗᵢ[ℂ] S)
      (J : EuclideanSpace ℂ (K × I × I) →ₗᵢ[ℂ] M)
      (U : Wire I M ≃ₗᵢ[ℂ] Wire I M),
      (∀ w, J w ∈ B) ∧
      (∀ x b, U (e x) b = J (privateSlice (share x) b)) ∧
      (∀ x b, reader J (U (e x) b) = privateSlice (share x) b) ∧
      (∀ x, Θ (U (Θ x)) = U.symm x) ∧
      (∀ x ∈ untouched Θ F O D, U x = F x) ∧
      ∀ (R : ℕ → Wire I M ≃ₗᵢ[ℂ] Wire I M) (x : Wire I M) (n : ℕ),
        (∀ i < n, path F R x i ∈ O ∧ path F R x i ∈ Dᗮ) →
        ∀ v : Input K I, ‖U (path U R x n) - route J (share v)‖ ≤
          2 * (∑ i ∈ Finset.range n, ‖D.orthogonalProjection (Θ (F (path F R x i)))‖) +
            ‖path F R x n - e v‖ := by
  let e := coordinates (K × I) S (by rw [Fintype.card_prod,size])
  obtain ⟨J,hJ⟩ := reserve (K × I × I) B (by simpa only [Fintype.card_prod,sq] using room)
  obtain ⟨U,hu,hb,hw,he⟩ := sharing_gate J e ht hf ho ha hr hd hi hp
    (route_sector sector J hJ) hrev
  refine ⟨e,J,U,hJ,hu,?_,hb,hw,he⟩
  intro x b
  rw [hu,decode]

end Distinctions.Observer.ServiceGate
