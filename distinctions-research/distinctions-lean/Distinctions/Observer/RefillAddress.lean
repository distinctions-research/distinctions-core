module

public import Distinctions.Observer.RefillOverlap
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# How many distinct addresses does the outgoing job need?

The reader may retain any environment. Exact recovery here means
that its output factors into the desired job and some residual vector.
Initially that residual may depend on the job. Comparing nonorthogonal
inputs removes this dependence before the ports are compared.
-/

noncomputable section
namespace Distinctions.Observer.Refill

open Finset
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]
variable {i j : Port} {U V : Vec → Vec} {p q : I → ℂ}

def pair (x : Vec) (p : I → ℂ) (t : Slot × I) : ℂ := x t.1 * p t.2

theorem joint (x y : Vec) (p q : I → ℂ) :
    star (pair x p) ⬝ᵥ pair y q = (star x ⬝ᵥ y) * (star p ⬝ᵥ q) := by
  simp only [pair,dotProduct,Fintype.sum_prod_type,Pi.star_apply,star_mul,
    sum_mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

theorem same (i : Port) (x y : Vec) :
    star (emit i x) ⬝ᵥ emit i y = star x ⬝ᵥ y := by
  apply sum_congr rfl
  intro k _
  simp only [emit,Pi.star_apply,star_mul,star_sign]
  rw [mul_assoc,← mul_assoc (sign i k),sign_sq,one_mul]

abbrev Reader (I J : Type) := (Slot × I → ℂ) → (Slot × J → ℂ)

def Isometry (D : Reader I J) : Prop :=
  ∀ x y, star (D x) ⬝ᵥ D y = star x ⬝ᵥ y

def Recovers (D : Reader I J) (i : Port) (U : Vec → Vec) (p : I → ℂ) : Prop :=
  ∀ x, Plane x → ∃ r : J → ℂ, D (pair (emit i x) p) = pair (U x) r

variable {D : Reader I J}

private theorem linked {x y : Vec} {r s : J → ℂ}
    (hd : Isometry D) (hu : Rotation U) (hx : Plane x) (hy : Plane y)
    (hr : D (pair (emit i x) p) = pair (U x) r)
    (hs : D (pair (emit i y) p) = pair (U y) s)
    (hne : star x ⬝ᵥ y ≠ 0) : r = s := by
  have hn : x ≠ 0 := by rintro rfl; simp at hne
  have hm : y ≠ 0 := by rintro rfl; simp at hne
  have g {u v : Vec} {w z : J → ℂ} (a : Plane u) (b : Plane v)
      (f : D (pair (emit i u) p) = pair (U u) w)
      (l : D (pair (emit i v) p) = pair (U v) z)
      (nz : star u ⬝ᵥ v ≠ 0) : star w ⬝ᵥ z = star p ⬝ᵥ p := by
    have he := hd (pair (emit i u) p) (pair (emit i v) p)
    rw [f,l,joint,joint,same,hu.unitary u v a b] at he
    exact mul_left_cancel₀ nz he
  have hk : star y ⬝ᵥ x ≠ 0 := by
    intro he
    apply hne
    rw [Matrix.star_dotProduct,he,star_zero]
  apply sub_eq_zero.mp
  apply dotProduct_star_self_eq_zero.mp
  rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    g hx hx hr hr (mt dotProduct_star_self_eq_zero.mp hn),
    g hy hy hs hs (mt dotProduct_star_self_eq_zero.mp hm),g hx hy hr hs hne,g hy hx hs hr hk]
  ring

theorem Recovers.fixed (h : Recovers D i U p) (hd : Isometry D) (hu : Rotation U) :
    ∃ r : J → ℂ, ∀ x, Plane x → D (pair (emit i x) p) = pair (U x) r := by
  obtain ⟨r,hr⟩ := h _ (vertex_plane 0)
  refine ⟨r,?_⟩
  intro x hx
  obtain ⟨s,hs⟩ := h x hx
  by_cases hz : x = 0
  · have he : U x = 0 := dotProduct_star_self_eq_zero.mp (by
      rw [hu.unitary x x hx hx,hz]; simp)
    rw [hs,he]
    funext k
    simp [pair]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
  obtain ⟨v,hv⟩ := h _ (vertex_plane k)
  have ha : v = s := linked hd hu (vertex_plane k) hx hv hs (by
    rw [evaluation k hx]; exact hk)
  have hb : r = v := linked hd hu (vertex_plane 0) (vertex_plane k) hr hv (by
    rw [trine]; split <;> norm_num)
  rw [hb,ha,hs]

/-- Every pair of allowed address vectors from different ports is
orthogonal. In particular the address sets can be mixed-state supports. -/
theorem orthogonal (h : i ≠ j) (hd : Isometry D) (hu : Rotation U) (hv : Rotation V)
    (ha : Recovers D i U p) (hb : Recovers D j V q) : star p ⬝ᵥ q = 0 := by
  obtain ⟨r,hr⟩ := ha.fixed hd hu
  obtain ⟨s,hs⟩ := hb.fixed hd hv
  apply obstruction (b := star r ⬝ᵥ s) h hu hv
  intro x y hx hy
  rw [← joint,← joint,← hd,hr x hx,hs y hy]

open Matrix

theorem four (hd : Isometry D) (W : Port → Vec → Vec) (a : Port → I → ℂ)
    (hw : ∀ k, Rotation (W k)) (ha : ∀ k, star (a k) ⬝ᵥ a k = 1)
    (hr : ∀ k, Recovers D k (W k) (a k)) : 4 ≤ Fintype.card I := by
  let A : Matrix I Port ℂ := Matrix.of fun k l => a l k
  have he : Aᴴ * A = 1 := by
    ext k l
    rw [one_apply]
    change star (a k) ⬝ᵥ a l = _
    split
    · subst l; exact ha k
    · exact orthogonal (by assumption) hd (hw k) (hw l) (hr k) (hr l)
  have h := (rank_mul_le_right Aᴴ A).trans A.rank_le_card_height
  simpa [he,Port] using h

def label (i : Port) : Port → ℂ := fun j => if j = i then 1 else 0

def inverse : Reader Port Port := fun z t => sign t.2 t.1 * z t

theorem inverse_unit : Isometry inverse := by
  intro x y
  apply sum_congr rfl
  intro t _
  simp only [inverse,Pi.star_apply,StarMul.star_mul,star_sign]
  rw [mul_assoc,← mul_assoc (sign t.2 t.1),sign_sq,one_mul]

theorem known_port (i : Port) : Recovers inverse i id (label i) := by
  intro x _
  refine ⟨label i,?_⟩
  funext ⟨k,j⟩
  by_cases h : j = i
  · subst j; simp [inverse,pair,label,emit,← mul_assoc]
  · simp [inverse,pair,label,h]

/-- The controlled inverse attains the lower bound. -/
theorem optimum :
    IsLeast {n : ℕ | ∃ (K L : Type) (_ : Fintype K) (_ : Fintype L)
      (M : Reader K L) (W : Port → Vec → Vec) (a : Port → K → ℂ),
      Fintype.card K = n ∧ Isometry M ∧ (∀ k, Rotation (W k)) ∧
        (∀ k, star (a k) ⬝ᵥ a k = 1) ∧ ∀ k, Recovers M k (W k) (a k)} 4 := by
  constructor
  · refine ⟨Port,Port,inferInstance,inferInstance,inverse,fun _ => id,label,
        Fintype.card_fin _,inverse_unit,?_,?_,known_port⟩
    · intro k
      exact ⟨fun _ h => h,fun y h => ⟨y,h,rfl⟩,fun _ _ _ _ => rfl⟩
    · intro k
      simp [label,dotProduct,apply_ite star]
  · rintro n ⟨K,L,_,_,M,W,a,rfl,hd,hw,ha,hr⟩
    exact four hd W a hw ha hr

end Distinctions.Observer.Refill
