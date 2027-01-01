module

public import Distinctions.Observer.FirstSlice

@[expose] public section

/-!
# Giving both logical writes a common two-dimensional input

If the slices occupy a line, keep its two images in the first column
of the two writes. Complete them together to an orthonormal basis of
the four output words. The unused coordinate has coefficient zero
for every slice. The argument also covers empty families.
-/

noncomputable section
namespace Distinctions.Observer.FirstSlice

open Matrix Module
open scoped Matrix ComplexOrder ComplexInnerProductSpace

private abbrev Space := EuclideanSpace ℂ Pair
private abbrev Frame := OrthonormalBasis Pair ℂ Space

private def plane (b : Frame) (a : Bool) : Matrix Pair Bool ℂ :=
  Matrix.of fun i j => b (a,j) i

private theorem planes (b : Frame) :
    (plane b false)ᴴ * plane b false = 1 ∧
    (plane b true)ᴴ * plane b true = 1 ∧
    (plane b false)ᴴ * plane b true = 0 := by
  have h (a c i j : Bool) :
      ((plane b a)ᴴ * plane b c) i j = if (a,i) = (c,j) then 1 else 0 := by
    rw [← inner_matrix_col_col]
    exact orthonormal_iff_ite.mp b.orthonormal (a,i) (c,j)
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> simp [h,Matrix.one_apply]

private theorem complete_pair (U V : Matrix Pair Unit ℂ) (hu : Uᴴ*U = 1)
    (hv : Vᴴ*V = 1) (hz : Uᴴ*V = 0) :
    ∃ b : Frame, (∀ i, plane b false i false = U i ()) ∧
      (∀ i, plane b true i false = V i ()) := by
  let v : Pair → Space := fun p =>
    (WithLp.equiv 2 (Pair → ℂ)).symm (if p.1 then Vᵀ () else Uᵀ ())
  let s : Set Pair := {p | p.2 = false}
  have h' : Vᴴ*U = 0 := by
    simpa using congrArg Matrix.conjTranspose hz
  have h : Orthonormal ℂ (s.restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨⟨a,i⟩,hi⟩ ⟨⟨c,j⟩,hj⟩
    change i = false at hi
    change j = false at hj
    subst i j
    cases a <;> cases c <;>
      simp only [Set.restrict,v,Bool.false_eq_true,if_false,if_true,
        inner_matrix_col_col,hu,hv,hz,h'] <;> simp
  obtain ⟨b,hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (v := v)
    (by exact finrank_euclideanSpace)
  refine ⟨b,fun i => ?_,fun i => ?_⟩
  · rw [plane,of_apply,hb (false,false) rfl]
    rfl
  · rw [plane,of_apply,hb (true,false) rfl]
    rfl

variable {J : Type} [Fintype J]

/-- The common Gram and orthogonality identities suffice at every
rank, including zero. -/
theorem padded {A B : Matrix Pair J ℂ} (he : Aᴴ*A = Bᴴ*B) (hz : Aᴴ*B = 0) :
    ∃ (U V : Matrix Pair Bool ℂ) (W : Matrix Bool J ℂ),
      Uᴴ*U = 1 ∧ Vᴴ*V = 1 ∧ Uᴴ*V = 0 ∧ A = U*W ∧ B = V*W ∧ Wᴴ*W = Aᴴ*A := by
  have hr := (rank_two he hz).2
  rcases show A.rank = 0 ∨ A.rank = 1 ∨ A.rank = 2 by omega with h|h|h
  · obtain ⟨U,V,W,_,_,_,ha,hb,_⟩ :=
      factor (L := Fin 0) he hz ((Fintype.card_fin _).trans h.symm)
    have hA : A = 0 := by rw [ha]; ext; simp [Matrix.mul_apply]
    have hB : B = 0 := by rw [hb]; ext; simp [Matrix.mul_apply]
    let b : Frame := (stdOrthonormalBasis ℂ Space).reindex
      (Fintype.equivOfCardEq (by rw [Fintype.card_fin,finrank_euclideanSpace]))
    obtain ⟨h₀,h₁,h₂⟩ := planes b
    exact ⟨_,_,0,h₀,h₁,h₂,by simp [hA],by simp [hB],by simp [hA]⟩
  · obtain ⟨U,V,W,hu,hv,ho,ha,hb,hw⟩ :=
      factor (L := Unit) he hz (by rw [h]; simp)
    obtain ⟨b,hU,hV⟩ := complete_pair U V hu hv ho
    obtain ⟨h₀,h₁,h₂⟩ := planes b
    let Z : Matrix Bool J ℂ := Matrix.of fun i j => if i then 0 else W () j
    refine ⟨_,_,Z,h₀,h₁,h₂,?_,?_,?_⟩
    · rw [ha]
      ext i j
      simp [Matrix.mul_apply,Fintype.sum_bool,Z,hU]
    · rw [hb]
      ext i j
      simp [Matrix.mul_apply,Fintype.sum_bool,Z,hV]
    · rw [← hw]
      ext i j
      simp [Matrix.mul_apply,Fintype.sum_bool,Z]
  · exact qubit he hz h

end Distinctions.Observer.FirstSlice
