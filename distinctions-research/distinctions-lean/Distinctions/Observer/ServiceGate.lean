module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Completing a reversible service gate

A complex isometry is prescribed only on the trigger and the occupied
service columns. Pair its inputs with the time reversals of its outputs.
On a protected subspace keep the original search exactly. Completing a
conjugate-linear involution on the remaining space then gives a unitary
with the specified reversal, even for coherent superpositions of inputs.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate

open scoped InnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A partial conjugate-linear isometry recorded in both directions. -/
structure Exchange (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  rel : E → E → Prop
  zero : rel 0 0
  add : ∀ {x y u v}, rel x y → rel u v → rel (x + u) (y + v)
  scale : ∀ {x y}, rel x y → ∀ a : ℂ, rel (a • x) (star a • y)
  flip : ∀ {x y}, rel x y → rel y x
  norm : ∀ {x y}, rel x y → ‖y‖ = ‖x‖

namespace Exchange

def domain (G : Exchange E) : Submodule ℂ E where
  carrier := {x | ∃ y, G.rel x y}
  zero_mem' := ⟨0, G.zero⟩
  add_mem' := by
    rintro x y ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨_, G.add hu hv⟩
  smul_mem' := by
    rintro a x ⟨y, hy⟩
    exact ⟨_, G.scale hy a⟩

theorem unique (G : Exchange E) {x y z : E} (hy : G.rel x y) (hz : G.rel x z) : y = z := by
  have h := G.norm (G.add hy (G.scale hz (-1)))
  simp only [star_neg, star_one, neg_one_smul, add_neg_cancel, norm_zero,
    norm_eq_zero, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

private theorem pythagoras {x y u v : E} (h : ⟪x,y⟫_ℂ = 0) (k : ⟪u,v⟫_ℂ = 0)
    (e : ‖x‖^2 + ‖y‖^2 = ‖u‖^2 + ‖v‖^2) : ‖x + y‖ = ‖u + v‖ := by
  have he : ‖x + y‖^2 = ‖u + v‖^2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), h, k, map_zero,
      mul_zero, add_zero, add_zero, e]
  nlinarith [norm_nonneg (x + y), norm_nonneg (u + v)]

/-- Orthogonal exchanges can be specified independently. -/
def join (G H : Exchange E)
    (h : ∀ x ∈ G.domain, ∀ u ∈ H.domain, ⟪x,u⟫_ℂ = 0) : Exchange E where
  rel x y := ∃ a b c d, G.rel a b ∧ H.rel c d ∧ x = a + c ∧ y = b + d
  zero := ⟨0,0,0,0,G.zero,H.zero,(add_zero _).symm,(add_zero _).symm⟩
  add := by
    rintro _ _ _ _ ⟨a,b,c,d,hab,hcd,rfl,rfl⟩ ⟨e,f,g,i,hef,hgi,rfl,rfl⟩
    exact ⟨_,_,_,_, G.add hab hef, H.add hcd hgi, add_add_add_comm .., add_add_add_comm ..⟩
  scale := by
    rintro _ _ ⟨a,b,c,d,hab,hcd,rfl,rfl⟩ z
    exact ⟨_,_,_,_, G.scale hab z, H.scale hcd z, smul_add .., smul_add ..⟩
  flip := by
    rintro _ _ ⟨a,b,c,d,hab,hcd,rfl,rfl⟩
    exact ⟨_,_,_,_,G.flip hab,H.flip hcd,rfl,rfl⟩
  norm := by
    rintro _ _ ⟨a,b,c,d,hab,hcd,rfl,rfl⟩
    exact pythagoras (h b ⟨_,G.flip hab⟩ d ⟨_,H.flip hcd⟩)
      (h a ⟨_,hab⟩ c ⟨_,hcd⟩) (by rw [G.norm hab, H.norm hcd])

theorem include_left (G H : Exchange E) {h} {x y : E} (hxy : G.rel x y) :
    (join G H h).rel x y :=
  ⟨_,_,_,_,hxy,H.zero,(add_zero _).symm,(add_zero _).symm⟩

theorem include_right (G H : Exchange E) {h} {x y : E} (hxy : H.rel x y) :
    (join G H h).rel x y :=
  ⟨_,_,_,_,G.zero,hxy,(zero_add _).symm,(zero_add _).symm⟩

private def bars {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι := (WithLp.equiv 2 (ι → ℂ)).symm fun i => star (x i)

private theorem bars_apply {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) (i : ι) :
    bars x i = star (x i) := rfl

/-- Coordinatewise conjugation fills the unused subspace. -/
private def filler (S : Submodule ℂ E) [FiniteDimensional ℂ S] : Exchange E :=
  let b := (stdOrthonormalBasis ℂ S).repr
  { rel := fun x y => ∃ u v : S, x = ↑u ∧ y = ↑v ∧ b v = bars (b u)
    zero := ⟨0,0,rfl,rfl, by ext i; simp [bars_apply]⟩
    add := by
      rintro _ _ _ _ ⟨a,b',rfl,rfl,hab⟩ ⟨c,d,rfl,rfl,hcd⟩
      refine ⟨a+c,b'+d,rfl,rfl,?_⟩
      rw [map_add, map_add, hab, hcd]
      ext i
      simp [bars_apply]
    scale := by
      rintro _ _ ⟨u,v,rfl,rfl,huv⟩ z
      refine ⟨z • u,star z • v,rfl,rfl,?_⟩
      rw [map_smul, map_smul, huv]
      ext i
      simp [bars_apply,mul_comm]
    flip := by
      rintro _ _ ⟨u,v,rfl,rfl,h⟩
      refine ⟨v,u,rfl,rfl,?_⟩
      rw [h]
      ext i
      simp [bars_apply]
    norm := by
      rintro _ _ ⟨u,v,rfl,rfl,h⟩
      change ‖v‖ = ‖u‖
      rw [← b.norm_map v, ← b.norm_map u, h, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [bars_apply] }

theorem complete (G : Exchange E) [FiniteDimensional ℂ E] :
    ∃ J : E ≃ₗᵢ⋆[ℂ] E, Function.Involutive J ∧ ∀ {x y}, G.rel x y → J x = y := by
  let S := G.domainᗮ
  have ortho : ∀ x ∈ G.domain, ∀ u ∈ (filler S).domain, ⟪x,u⟫_ℂ = 0 := by
    rintro x hx u ⟨_, a, b, rfl, _, _⟩
    exact (mem_orthogonal _ _).mp a.property x hx
  let H := join G (filler S) ortho
  have hall (x : E) : ∃ y, H.rel x y := by
    let p := G.domain.orthogonalProjection x
    let z : S := ⟨_, sub_orthogonalProjection_mem_orthogonal x⟩
    let b := (stdOrthonormalBasis ℂ S).repr
    let w := b.symm (bars (b z))
    obtain ⟨a,ha⟩ := (show ∃ a, G.rel p a from p.property)
    have hw : (filler S).rel z w := ⟨z,w,rfl,rfl,b.apply_symm_apply _⟩
    exact ⟨_,_,_,_,_,ha,hw,(add_sub_cancel _ _).symm,rfl⟩
  choose j hj using hall
  have inv : Function.Involutive j := fun x => H.unique (hj _) (H.flip (hj x))
  let J : E ≃ₗᵢ⋆[ℂ] E :=
    { toFun := j
      invFun := j
      left_inv := inv
      right_inv := inv
      map_add' := fun x y => H.unique (hj _) (H.add (hj x) (hj y))
      map_smul' := fun z x => H.unique (hj _) (H.scale (hj x) z)
      norm_map' := fun x => H.norm (hj x) }
  exact ⟨J, inv, fun hxy => H.unique (hj _) (include_left G (filler S) (h := ortho) hxy)⟩

variable (Θ : E ≃ₗᵢ⋆[ℂ] E) (S : Submodule ℂ E) (V : S →ₗᵢ[ℂ] E)

/-- Prescribe both directions simultaneously. -/
def pair (h : ∀ a b : S, ⟪(a:E), Θ (V b)⟫_ℂ = 0) : Exchange E where
  rel x y := ∃ a b : S, x = (a:E) + Θ (V b) ∧ y = (b:E) + Θ (V a)
  zero := ⟨0,0,by simp,by simp⟩
  add := by
    rintro _ _ _ _ ⟨a,b,rfl,rfl⟩ ⟨c,d,rfl,rfl⟩
    refine ⟨a+c,b+d,?_,?_⟩ <;> simp only [coe_add,map_add,add_add_add_comm]
  scale := by
    rintro _ _ ⟨a,b,rfl,rfl⟩ z
    refine ⟨z • a,star z • b,?_,?_⟩ <;>
      simp only [smul_add, coe_smul_of_tower, map_smul, Θ.map_smulₛₗ, starRingEnd_apply, star_star]
  flip := by
    rintro _ _ ⟨a,b,rfl,rfl⟩
    exact ⟨b,a,rfl,rfl⟩
  norm := by
    rintro _ _ ⟨a,b,rfl,rfl⟩
    exact pythagoras (h b a) (h a b) (by simp [add_comm])

variable (F : E ≃ₗᵢ[ℂ] E) (W : Submodule ℂ E)

/-- Keep the nominal search on the protected columns. -/
def protectedSearch (hr : ∀ x, Θ (F (Θ (F x))) = x)
    (hw : ∀ x ∈ W, Θ (F x) ∈ W) : Exchange E where
  rel x y := x ∈ W ∧ y = Θ (F x)
  zero := ⟨W.zero_mem, by simp⟩
  add := by
    rintro _ _ _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩
    exact ⟨W.add_mem hx hy, by simp⟩
  scale := by
    rintro _ _ ⟨hx,rfl⟩ z
    exact ⟨W.smul_mem z hx, by rw [map_smul, Θ.map_smulₛₗ, starRingEnd_apply]⟩
  flip := by
    rintro _ _ ⟨hx,rfl⟩
    exact ⟨hw _ hx,(hr _).symm⟩
  norm := by
    rintro _ _ ⟨_,rfl⟩
    simp

end Exchange

open Exchange

variable (Θ : E ≃ₗᵢ⋆[ℂ] E) (F : E ≃ₗᵢ[ℂ] E)
    (S W : Submodule ℂ E) (V : S →ₗᵢ[ℂ] E)

/-- One unitary serves the prescribed columns, acts as the nominal
search on W, and runs backward after conjugating by Θ. No assumption
is made on the unused dimensions. -/
theorem reversible [FiniteDimensional ℂ E] (ht : Function.Involutive Θ)
    (hr : ∀ x, Θ (F (Θ (F x))) = x) (hw : ∀ x ∈ W, Θ (F x) ∈ W)
    (hs : ∀ a b : S, ⟪(a:E), Θ (V b)⟫_ℂ = 0)
    (hx : ∀ a : S, (a:E) ∈ Wᗮ) (hy : ∀ b : S, Θ (V b) ∈ Wᗮ) :
    ∃ U : E ≃ₗᵢ[ℂ] E, (∀ a : S, U a = V a) ∧ (∀ x ∈ W, U x = F x) ∧
      ∀ x, Θ (U (Θ x)) = U.symm x := by
  let G := pair Θ S V hs
  let H := protectedSearch Θ F W hr hw
  have ortho : ∀ x ∈ G.domain, ∀ u ∈ H.domain, ⟪x,u⟫_ℂ = 0 := by
    rintro x ⟨_,a,b,rfl,_⟩ u ⟨_,hu,_⟩
    rw [inner_add_left, (mem_orthogonal' W _).mp (hx a) u hu,
      (mem_orthogonal' W _).mp (hy b) u hu, add_zero]
  obtain ⟨J,hj,hg⟩ := (join G H ortho).complete
  let U : E ≃ₗᵢ[ℂ] E := J.trans Θ
  refine ⟨U, ?_, ?_, ?_⟩
  · intro a
    have h : G.rel a (Θ (V a)) := ⟨a,0,by simp,by simp⟩
    change Θ (J a) = V a
    rw [hg (include_left G H h), ht]
  · intro x h
    have hx' : H.rel x (Θ (F x)) := ⟨h,rfl⟩
    change Θ (J x) = F x
    rw [hg (include_right G H hx'), ht]
  · intro x
    apply U.injective
    rw [U.apply_symm_apply]
    change Θ (J (Θ (Θ (J (Θ x))))) = x
    rw [ht, hj, ht]

/-- A bound for a superposition that nearly avoids the modified columns. -/
theorem near {U : E ≃ₗᵢ[ℂ] E} (hw : ∀ x ∈ W, U x = F x)
    (x w : E) (h : w ∈ W) :
    ‖U x - F x‖ ≤ 2 * ‖x - w‖ := by
  rw [show U x - F x = U (x-w) - F (x-w) by rw [map_sub,map_sub,hw w h]; abel]
  exact (norm_sub_le _ _).trans_eq (by rw [U.norm_map, F.norm_map, two_mul])

end Distinctions.Observer.ServiceGate
