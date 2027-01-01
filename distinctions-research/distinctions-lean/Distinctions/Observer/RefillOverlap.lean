module

public import Distinctions.Observer.RefillGeometry

@[expose] public section

/-!
# Two different ports have unequal singular values

The two sign patterns agree in exactly one coordinate. Compressing
their product to the singlet plane gives eigenvalue 1/3 along the
corresponding trine vertex and −1 across it. A common isometric
decoder would have to compensate both values with the same pair
of address and environment overlaps, even with independent changes
of logical basis.
-/

noncomputable section
namespace Distinctions.Observer.Refill

open Finset
open scoped ComplexOrder

theorem coincide {i j : Port} (h : i ≠ j) :
    ∃ k : Slot, ∀ l, inside i l = inside j l ↔ l = k :=
  (by decide : ∀ p q : Port, p ≠ q →
    ∃ k : Slot, ∀ l, inside p l = inside q l ↔ l = k) i j h

theorem cross {i j : Port} (h : i ≠ j) :
    ∃ k : Slot, ∀ x y : Vec,
      star (emit i x) ⬝ᵥ emit j y = 2 * star (x k) * y k - star x ⬝ᵥ y := by
  obtain ⟨k,hk⟩ := coincide h
  refine ⟨k,fun x y => ?_⟩
  have g (l : Slot) : star (emit i x l) * emit j y l =
      (if l = k then 2 * star (x l) * y l else 0) - star (x l) * y l := by
    simp only [← hk l]
    simp only [emit,star_mul,star_sign]
    unfold sign
    cases inside i l <;> cases inside j l <;> simp <;> ring
  simp only [dotProduct,Pi.star_apply,g,sum_sub_distrib]
  simp

/-- The witness need not be normalized. -/
def HasRatio (i j : Port) (r : ℂ) : Prop :=
  ∃ x : Vec, Plane x ∧ star x ⬝ᵥ x ≠ 0 ∧
    ∀ y, Plane y → star (emit i x) ⬝ᵥ emit j y = (star x ⬝ᵥ y) * r

theorem ratios {i j : Port} (h : i ≠ j) :
    HasRatio i j (-1) ∧ HasRatio i j (1/3) := by
  obtain ⟨k,hk⟩ := cross h
  constructor
  · have pairs : ∀ k : Slot, ∃ l m : Slot, l ≠ k ∧ m ≠ k ∧ l ≠ m := by decide
    obtain ⟨l,m,hl,hm,hlm⟩ := pairs k
    let x := vertex l - vertex m
    have hz : x k = 0 := by simp [x,vertex,hl,hm]
    have hx : Plane x := by
      simp only [Plane,x,Pi.sub_apply,sum_sub_distrib]
      rw [show ∑ i, vertex l i = 0 from vertex_plane l,
        show ∑ i, vertex m i = 0 from vertex_plane m,sub_zero]
    refine ⟨x,hx,?_,fun y _ => ?_⟩
    · intro hn
      have hh := congrFun (dotProduct_star_self_eq_zero.mp hn) l
      norm_num [x,vertex,Ne.symm hlm] at hh
    · rw [hk,hz]; simp
  · refine ⟨vertex k,vertex_plane k,?_,fun y hy => ?_⟩
    · norm_num [trine]
    · rw [hk,evaluation k hy]
      norm_num [vertex]
      ring

/-- Only the action of a logical rotation on the plane is used. -/
structure Rotation (U : Vec → Vec) : Prop where
  into : ∀ x, Plane x → Plane (U x)
  onto : ∀ y, Plane y → ∃ x, Plane x ∧ U x = y
  unitary : ∀ x y, Plane x → Plane y → star (U x) ⬝ᵥ U y = star x ⬝ᵥ y

private theorem comparison {x t : Vec} {r s : ℂ} (hx : Plane x) (ht : Plane t)
    (hne : star x ⬝ᵥ x ≠ 0) (he : star t ⬝ᵥ t = star x ⬝ᵥ x)
    (h : ∀ y, Plane y → (star x ⬝ᵥ y) * r = (star t ⬝ᵥ y) * s) :
    r * star r = s * star s := by
  have a := h x hx
  have b := congrArg star (h t ht)
  rw [he] at b
  have hm (u v : Vec) : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
    simp [dotProduct,mul_comm]
  rw [star_mul,star_mul,hm,hm] at b
  apply mul_left_cancel₀ hne
  rw [← mul_assoc,a]
  calc
    _ = (star r * (star t ⬝ᵥ x)) * s := by ring
    _ = _ := by rw [b]; ring

variable {i j : Port} {U V : Vec → Vec} {a b : ℂ}

theorem HasRatio.rigid {r : ℂ} (h : HasRatio i j r)
    (hu : Rotation U) (hv : Rotation V)
    (hg : ∀ x y, Plane x → Plane y →
      (star (emit i x) ⬝ᵥ emit j y) * a = (star (U x) ⬝ᵥ V y) * b) :
    (r*a) * star (r*a) = b * star b := by
  obtain ⟨x,hx,hn,hr⟩ := h
  obtain ⟨t,ht,he⟩ := hv.onto _ (hu.into x hx)
  have heq : star t ⬝ᵥ t = star x ⬝ᵥ x := by
    rw [← hv.unitary t t ht ht,he,hu.unitary x x hx hx]
  apply comparison hx ht hn heq
  intro y hy
  rw [← mul_assoc,← hr y hy,hg _ _ hx hy,← he,hv.unitary t y ht hy]

theorem obstruction (h : i ≠ j) (hu : Rotation U) (hv : Rotation V)
    (hg : ∀ x y, Plane x → Plane y →
      (star (emit i x) ⬝ᵥ emit j y) * a = (star (U x) ⬝ᵥ V y) * b) : a = 0 := by
  obtain ⟨f,g⟩ := ratios h
  have he := (f.rigid hu hv hg).trans (g.rigid hu hv hg).symm
  simp only [star_mul,star_neg,star_one,star_div₀,star_ofNat] at he
  have hs : a * star a = 0 := by linear_combination 9/8 * he
  simpa using hs

end Distinctions.Observer.Refill
