module

public import Distinctions.Observer.BorrowService

@[expose] public section

/-!
# Both signs are needed in every conserved sector

The projections to the two eigenspaces have the same rank on a
space orthogonal to its exchanged copy. In the other direction pair
one embedding into each eigenspace. Adding the embeddings and
normalizing produces the first write.
-/

noncomputable section
namespace Distinctions.Observer.Borrow

open Module
open scoped InnerProductSpace ComplexConjugate

variable {S E : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def evenSpace (J : E ≃ₗᵢ[ℂ] E) : Submodule ℂ E :=
  LinearMap.ker (J.toLinearEquiv.toLinearMap - LinearMap.id)

def oddSpace (J : E ≃ₗᵢ[ℂ] E) : Submodule ℂ E :=
  LinearMap.ker (J.toLinearEquiv.toLinearMap + LinearMap.id)

variable {J : E ≃ₗᵢ[ℂ] E}

theorem even_iff {x : E} : x ∈ evenSpace J ↔ J x = x := by
  change J x - x = 0 ↔ _
  exact sub_eq_zero

theorem odd_iff {x : E} : x ∈ oddSpace J ↔ J x = -x := by
  change J x + x = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

theorem perpendicular {x y : E} (hx : J x = x) (hy : J y = -y) :
    ⟪x, y⟫_ℂ = 0 := by
  have h := J.inner_map_map x y
  rw [hx,hy,inner_neg_right] at h
  have hz : (2:ℂ) * ⟪x, y⟫_ℂ = 0 := by
    rw [two_mul,← neg_eq_iff_add_eq_zero]
    exact h
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem projections [FiniteDimensional ℂ E] (hj : Function.Involutive J)
    (V : S →ₗᵢ[ℂ] E) (ho : ∀ x y, ⟪V x, J (V y)⟫_ℂ = 0) :
    finrank ℂ S ≤ min (finrank ℂ (evenSpace J)) (finrank ℂ (oddSpace J)) := by
  let f := V.toLinearMap
  let g := (J.toLinearEquiv.toLinearMap.comp f)
  have he (x : S) : (f + g) x ∈ evenSpace J := by
    apply even_iff.mpr
    change J (V x + J (V x)) = V x + J (V x)
    rw [map_add,hj _,add_comm]
  have hd (x : S) : (f - g) x ∈ oddSpace J := by
    apply odd_iff.mpr
    change J (V x - J (V x)) = -(V x - J (V x))
    rw [map_sub,hj _,neg_sub]
  apply le_min
  · apply LinearMap.finrank_le_finrank_of_injective (f := (f+g).codRestrict _ he)
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have eq : V x + J (V x) = 0 := congrArg Subtype.val hx
    have z := congrArg (fun y => ⟪V x, y⟫_ℂ) eq
    dsimp only at z
    rwa [inner_add_right,ho,add_zero,V.inner_map_map,inner_zero_right,inner_self_eq_zero] at z
  · apply LinearMap.finrank_le_finrank_of_injective (f := (f-g).codRestrict _ hd)
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have eq : V x - J (V x) = 0 := congrArg Subtype.val hx
    have z := congrArg (fun y => ⟪V x, y⟫_ℂ) eq
    dsimp only at z
    rwa [inner_sub_right,ho,sub_zero,V.inner_map_map,inner_zero_right,inner_self_eq_zero] at z

theorem fit [FiniteDimensional ℂ S] [FiniteDimensional ℂ E] (T : Submodule ℂ E)
    (h : finrank ℂ S ≤ finrank ℂ T) : ∃ U : S →ₗᵢ[ℂ] E, ∀ x, U x ∈ T := by
  obtain ⟨L,hl⟩ := ServiceGate.reserve (Fin (finrank ℂ S)) T (by simpa)
  exact ⟨L.comp (stdOrthonormalBasis ℂ S).repr.toLinearIsometry,fun x => hl _⟩

theorem paired (U W : S →ₗᵢ[ℂ] E) (hu : ∀ x, U x ∈ evenSpace J)
    (hw : ∀ x, W x ∈ oddSpace J) :
    ∃ V : S →ₗᵢ[ℂ] E, ∀ x y, ⟪V x, J (V y)⟫_ℂ = 0 := by
  have plus (x : S) := even_iff.mp (hu x)
  have minus (x : S) := odd_iff.mp (hw x)
  have z (x y : S) := perpendicular (plus x) (minus y)
  have zz (x y : S) : ⟪W x, U y⟫_ℂ = 0 := inner_eq_zero_symm.mpr (z _ _)
  let c : ℂ := ↑((Real.sqrt 2)⁻¹)
  have hc : conj c * c = 1/2 := by
    unfold c
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  let L := c • (U.toLinearMap + W.toLinearMap)
  have hh (x y : S) : ⟪L x, L y⟫_ℂ = ⟪x, y⟫_ℂ := by
    change ⟪c • (U x + W x), c • (U y + W y)⟫_ℂ = _
    rw [inner_smul_left,inner_smul_right,← mul_assoc,hc,
      inner_add_left,inner_add_right,inner_add_right,z,zz,U.inner_map_map,W.inner_map_map]
    ring
  refine ⟨L.isometryOfInner hh,fun x y => ?_⟩
  change ⟪c • (U x + W x), J (c • (U y + W y))⟫_ℂ = _
  rw [map_smul,map_add,plus,minus,inner_smul_left,inner_smul_right,inner_add_left,
    inner_add_right,inner_add_right,inner_neg_right,inner_neg_right,z,zz,
    U.inner_map_map,W.inner_map_map]
  ring

theorem criterion [FiniteDimensional ℂ S] [FiniteDimensional ℂ E]
    (A : S ≃ₗᵢ[ℂ] S) (B : S →ₗᵢ[ℂ] E) (hj : Function.Involutive J)
    (ha : Function.Involutive A) :
    Service J A B ↔ finrank ℂ S ≤ min (finrank ℂ (evenSpace J)) (finrank ℂ (oddSpace J)) := by
  rw [orbit hj ha]
  constructor
  · rintro ⟨V,h⟩
    exact projections hj V h
  · intro h
    obtain ⟨U,hu⟩ := fit (S := S) (evenSpace J) (le_min_iff.mp h).1
    obtain ⟨W,hw⟩ := fit (S := S) (oddSpace J) (le_min_iff.mp h).2
    exact paired U W hu hw

end Distinctions.Observer.Borrow
