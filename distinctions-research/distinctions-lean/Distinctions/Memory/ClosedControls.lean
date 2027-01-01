module

public import Distinctions.Memory.Controls

@[expose] public section

/-!
# The topology on a closed collection of reversible controls

Use the forward and inverse matrices together as coordinates. Evaluation
on the spanning set of physical preparations embeds the endomorphism
space as a closed subspace. Thus all maps sending the compact body into
itself lie in a compact set. Inversion swaps the coordinates, and group
multiplication uses matrix products in opposite orders.
-/

noncomputable section
namespace Distinctions.Memory
open Set Branch
universe u

variable {J : Type u} [NormedAddCommGroup J] [NormedSpace ℝ J] {H : Body J}

namespace Gate

def identity (H : Body J) : Gate H :=
  ⟨LinearEquiv.refl ℝ J,fun h => h,fun h => h⟩

def inverse (C : Gate H) : Gate H := ⟨C.U.symm,C.back,C.fwd⟩

def compose (C W : Gate H) : Gate H :=
  ⟨W.U.trans C.U,fun h => C.fwd (W.fwd h),fun h => W.back (C.back h)⟩

theorem eq_of_apply {C W : Gate H} (h : ∀ z, C.U z = W.U z) : C = W := by
  rcases C with ⟨C,hf,hb⟩
  rcases W with ⟨W,hw,hv⟩
  have eq : C = W := LinearEquiv.ext h
  cases eq
  rfl

end Gate

variable [FiniteDimensional ℝ J]

/-- The operational assumptions on the permitted reversible gates. -/
structure ClosedControls (H : Body J) where
  allowed : Gate H → Prop
  unit : allowed (Gate.identity H)
  inverse : ∀ C, allowed C → allowed C.inverse
  compose : ∀ C W, allowed C → allowed W → allowed (C.compose W)
  closed : IsClosed (Reader.point '' {C | allowed C})

namespace ClosedControls
variable (C : ClosedControls H)

def Carrier := {g : Gate H // C.allowed g}

instance : Group C.Carrier where
  one := ⟨Gate.identity H,C.unit⟩
  mul g h := ⟨g.val.compose h.val,C.compose _ _ g.property h.property⟩
  inv g := ⟨g.val.inverse,C.inverse _ g.property⟩
  one_mul _ := Subtype.ext (Gate.eq_of_apply fun _ => rfl)
  mul_one _ := Subtype.ext (Gate.eq_of_apply fun _ => rfl)
  mul_assoc _ _ _ := Subtype.ext (Gate.eq_of_apply fun _ => rfl)
  inv_mul_cancel g := Subtype.ext (Gate.eq_of_apply fun x => g.val.U.symm_apply_apply x)

def point (g : C.Carrier) := Reader.point g.val

instance : TopologicalSpace C.Carrier := TopologicalSpace.induced C.point inferInstance

theorem embedding : Topology.IsEmbedding C.point :=
  ⟨Topology.IsInducing.induced _, fun _ _ h => Subtype.ext (Controls.point_injective h)⟩

instance : T2Space C.Carrier := C.embedding.t2Space

instance : IsTopologicalGroup C.Carrier where
  continuous_mul := by
    apply C.embedding.isInducing.continuous_iff.mpr
    have hx : Continuous (fun g : C.Carrier × C.Carrier => C.point g.1) :=
      C.embedding.continuous.comp continuous_fst
    have hy : Continuous (fun g : C.Carrier × C.Carrier => C.point g.2) :=
      C.embedding.continuous.comp continuous_snd
    exact (hx.fst.clm_comp hy.fst).prodMk (hy.snd.clm_comp hx.snd)
  continuous_inv := by
    apply C.embedding.isInducing.continuous_iff.mpr
    exact C.embedding.continuous.snd.prodMk C.embedding.continuous.fst

def controls : Controls C.Carrier H where
  gate g := g.val
  unit _ := rfl
  act _ _ _ := rfl
  continuous := C.embedding.continuous

theorem range_controls : range C.controls.gate = {g | C.allowed g} := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    exact a.property
  · intro h
    exact ⟨⟨g,h⟩,rfl⟩

theorem compact_endomorphisms (hc : IsCompact H.K) :
    IsCompact {T : Op J | ∀ z ∈ H.K, T z ∈ H.K} := by
  let A : Op J →ₗ[ℝ] (H.K → J) :=
    { toFun T z := T z
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hi : Function.Injective A := by
    intro T U h
    exact LinearMap.ext_on H.spans fun z hz => congrFun h ⟨z,hz⟩
  have he : {T : Op J | ∀ z ∈ H.K, T z ∈ H.K} =
      A ⁻¹' univ.pi (fun _ : H.K => H.K) := by
    ext T
    constructor
    · exact fun h z _ => h z z.property
    · exact fun h z hz => h ⟨z,hz⟩ (mem_univ _)
  rw [he]
  exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)).isCompact_preimage
    (isCompact_univ_pi (fun _ => hc))

theorem compact (hc : IsCompact H.K) : CompactSpace C.Carrier := by
  rw [← isCompact_univ_iff, C.embedding.isCompact_iff]
  have he : C.point '' univ = Reader.point '' {g | C.allowed g} := by
    rw [← C.range_controls, ← image_univ, image_image]
    rfl
  rw [he]
  have hT := compact_endomorphisms hc
  refine (hT.prod hT).of_isClosed_subset C.closed ?_
  rintro _ ⟨g,_,rfl⟩
  exact ⟨fun _ hz => g.fwd hz, fun _ hz => g.back hz⟩

/-- Realize exactly the given set of gates, with the topology induced
by physical forward and inverse matrices. -/
theorem realize (P : Gate H → Prop) (hc : IsCompact H.K) (hu : P (Gate.identity H))
    (hi : ∀ g, P g → P g.inverse) (hm : ∀ g h, P g → P h → P (g.compose h))
    (hclosed : IsClosed (Reader.point '' {g | P g})) :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : CompactSpace G)
      (_ : T2Space G) (_ : IsTopologicalGroup G) (A : Controls G H),
      range A.gate = {g | P g} := by
  let D : ClosedControls H := ⟨P,hu,hi,hm,hclosed⟩
  exact ⟨D.Carrier,inferInstance,inferInstance,D.compact hc,inferInstance,inferInstance,
    D.controls,D.range_controls⟩

end ClosedControls
end Distinctions.Memory
