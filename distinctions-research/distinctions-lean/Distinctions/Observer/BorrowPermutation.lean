module

public import Distinctions.Observer.BorrowSector

@[expose] public section

/-!
# Exchange on basis labels

Choose one label from each orbit of size two. An odd vector is
determined by its coordinates there. Every assignment of those
coordinates has both an even and an odd extension. This works equally
well on a single conserved sector.
-/

noncomputable section
namespace Distinctions.Observer.Borrow

open Module

variable {ι : Type*} [Fintype ι] {p : ι → ι} {pick : ι → Prop}

/-- The first condition excludes fixed labels as well as double counting. -/
structure Representatives (p : ι → ι) (pick : ι → Prop) : Prop where
  separate : ∀ i, pick i → ¬pick (p i)
  cover : ∀ i, pick i ∨ pick (p i) ∨ p i = i

def move (p : ι → ι) (hp : Function.Involutive p) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Function.Involutive.toPerm p hp)

theorem moved (hp : Function.Involutive p) (v : EuclideanSpace ℂ ι) (i : ι) :
    move p hp v i = v (p i) := rfl

theorem twice (hp : Function.Involutive p) : Function.Involutive (move p hp) := by
  intro x
  ext i
  rw [moved,moved,hp i]

def select (pick : ι → Prop) (U : Submodule ℂ (EuclideanSpace ℂ ι)) :
    U →ₗ[ℂ] ({i // pick i} → ℂ) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Representatives.complete_odd (h : Representatives p pick) (hp : Function.Involutive p) :
    Function.Injective (select pick (oddSpace (move p hp))) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have zero (i : ι) (hi : pick i) : x.val i = 0 := congrFun hx ⟨i,hi⟩
  have neg (i : ι) : x.val (p i) = -(x.val i) :=
    congrArg (fun v : EuclideanSpace ℂ ι => v i) (odd_iff.mp x.property)
  apply Subtype.ext
  ext i
  change x.val i = 0
  rcases h.cover i with hl|hr|hf
  · exact zero i hl
  · exact neg_eq_zero.mp ((neg i).symm.trans (zero _ hr))
  · have he := neg i
    rw [hf] at he
    have hz : (2:ℂ) * x.val i = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem Representatives.extensions (h : Representatives p pick) (hp : Function.Involutive p)
    (w : {i // pick i} → ℂ) :
    (∃ x, select pick (evenSpace (move p hp)) x = w) ∧
    (∃ y, select pick (oddSpace (move p hp)) y = w) := by
  classical
  let v : EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm (fun i => if hi : pick i then w ⟨i,hi⟩ else 0)
  let J := move p hp
  have yes (i : {i // pick i}) : v i.val = w i := by
    change (if hi : pick i.val then w ⟨i.val,hi⟩ else 0) = w i
    rw [dif_pos i.property]
  have no (i : {i // pick i}) : J v i.val = 0 := by
    change (if hi : pick (p i.val) then w ⟨p i.val,hi⟩ else 0) = 0
    rw [dif_neg (h.separate _ i.property)]
  have hh : J (J v) = v := twice hp v
  constructor
  · have he : J (v + J v) = v + J v := by rw [map_add,hh,add_comm]
    refine ⟨⟨_,even_iff.mpr he⟩,?_⟩
    funext i
    change v i.val + J v i.val = _
    rw [yes,no,add_zero]
  · have he : J (v - J v) = -(v - J v) := by rw [map_sub,hh,neg_sub]
    refine ⟨⟨_,odd_iff.mpr he⟩,?_⟩
    funext i
    change v i.val - J v i.val = _
    rw [yes,no,sub_zero]

variable [Fintype {i // pick i}]

theorem Representatives.multiplicity (h : Representatives p pick) (hp : Function.Involutive p) :
    min (finrank ℂ (evenSpace (move p hp))) (finrank ℂ (oddSpace (move p hp))) =
      Fintype.card {i // pick i} := by
  have he : Function.Surjective (select pick (evenSpace (move p hp))) :=
    fun w => (h.extensions hp w).1
  have ho : Function.Surjective (select pick (oddSpace (move p hp))) :=
    fun w => (h.extensions hp w).2
  apply le_antisymm
  · exact (min_le_right _ _).trans (by
      simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective
        (h.complete_odd hp))
  · apply le_min
    · have le := (select pick (evenSpace (move p hp))).finrank_range_le
      rwa [LinearMap.range_eq_top.mpr he,finrank_top,Module.finrank_pi] at le
    · have le := (select pick (oddSpace (move p hp))).finrank_range_le
      rwa [LinearMap.range_eq_top.mpr ho,finrank_top,Module.finrank_pi] at le

theorem permutation_criterion {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A : S ≃ₗᵢ[ℂ] S) (B : S →ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (hp : Function.Involutive p) (ha : Function.Involutive A) (h : Representatives p pick) :
    Service (move p hp) A B ↔ finrank ℂ S ≤ Fintype.card {i // pick i} := by
  rw [criterion A B (twice hp) ha,h.multiplicity hp]

end Distinctions.Observer.Borrow
