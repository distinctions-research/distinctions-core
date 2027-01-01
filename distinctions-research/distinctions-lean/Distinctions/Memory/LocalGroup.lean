module

public import Distinctions.Memory.Flow
public import Distinctions.Memory.Transfer
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

/-!
# Physical motions in the connected group of local units

A closed monoid of channels on a compact spanning base is compact.
Its reversible elements, equipped with both the forward and inverse
coordinates, form a compact topological group. Every continuous path
of such elements starting at the identity lies in its identity
component. Together with the product formula, this puts the velocity
of any two-sided channel path in an actual connected local orbit.
-/

noncomputable section
namespace Distinctions.Memory

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The ambient set records which channels are physically available. -/
structure LocalGroup (S : Set (V →L[ℝ] V)) where
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [isTopologicalGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  [connected : ConnectedSpace G]
  op : G → V →L[ℝ] V
  continuous : Continuous op
  unit : op 1 = 1
  act : ∀ g h, op (g*h) = op g * op h
  valid : ∀ g, op g ∈ S
  lifts : ∀ c : ℝ → V →L[ℝ] V, c 0 = 1 →
    (∀ t, c t ∈ S ∧ c t * c (-t) = 1) → Continuous c → ∀ t, c t ∈ Set.range op

attribute [instance] LocalGroup.group LocalGroup.topology LocalGroup.isTopologicalGroup
  LocalGroup.compact LocalGroup.t2 LocalGroup.connected

namespace LocalGroup

theorem units_compact {M : Type*} [Monoid M] [TopologicalSpace M]
    [T2Space M] [ContinuousMul M] [CompactSpace M] : CompactSpace Mˣ := by
  let P := {p : M × M | p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}
  have hp : IsClosed P := (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.mul continuous_fst) continuous_const)
  let u : P → Mˣ := fun p => ⟨p.val.1,p.val.2,p.property.1,p.property.2⟩
  have hu : Continuous u := Units.continuous_iff.mpr
    ⟨continuous_subtype_val.fst,continuous_subtype_val.snd⟩
  have hr : Function.Surjective u :=
    fun x => ⟨⟨(x.val,x.inv),x.val_inv,x.inv_val⟩,Units.ext rfl⟩
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hp.isCompact
  rw [← isCompact_univ_iff, ← Set.range_eq_univ.mpr hr]
  exact isCompact_range hu

variable (S : Set (V →L[ℝ] V))

/-- Evaluate on all preparations. The spanning condition makes this a
closed embedding even though the family of evaluations may be infinite. -/
theorem compact_channels [FiniteDimensional ℝ V] (K : Body V) (hk : IsCompact K.K)
    (hc : IsClosed S) (hv : ∀ a ∈ S, ∀ x ∈ K.K, a x ∈ K.K) : IsCompact S := by
  let E : (V →L[ℝ] V) →ₗ[ℝ] (K.K → V) :=
    { toFun := fun L x => L x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective E := by
    intro a b hab
    exact LinearMap.ext_on K.spans fun x hx => congrFun hab ⟨x,hx⟩
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact (he.isCompact_preimage (isCompact_univ_pi (fun _ : K.K => hk))).of_isClosed_subset hc
    (fun a ha x _ => hv a ha x x.property)

def monoid (h₁ : (1 : V →L[ℝ] V) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : Submonoid (V →L[ℝ] V) where
  carrier := S
  one_mem' := h₁
  mul_mem' := fun ha hb => hm _ ha _ hb

def ofCompact (hc : IsCompact S) (h₁ : (1 : V →L[ℝ] V) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : LocalGroup S := by
  let M := monoid S h₁ hm
  letI : CompactSpace M := isCompact_iff_compactSpace.mp hc
  letI : CompactSpace (↥M)ˣ := units_compact
  let G := Subgroup.connectedComponentOfOne (↥M)ˣ
  letI : CompactSpace G := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : ConnectedSpace G := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let op : G → V →L[ℝ] V := fun g => g.val.val.val
  have ho : Continuous op := continuous_subtype_val.comp
    (Units.continuous_val.comp continuous_subtype_val)
  refine { G := G
           op := op
           continuous := ho
           unit := rfl
           act := fun _ _ => rfl
           valid := fun g => g.val.val.property
           lifts := ?_ }
  intro c h₀ hs hcont t
  let d : ℝ → M := fun s => ⟨c s,(hs s).1⟩
  have hd : Continuous d := hcont.subtype_mk _
  have hinv (s : ℝ) : d s * d (-s) = 1 := Subtype.ext (hs s).2
  let f : ℝ → (↥M)ˣ := fun s => ⟨d s,d (-s),hinv s,by simpa using hinv (-s)⟩
  have hf : Continuous f := Units.continuous_iff.mpr ⟨hd,hd.comp continuous_neg⟩
  have he : f 0 = 1 := Units.ext (Subtype.ext h₀)
  have ht : f t ∈ G := (isPreconnected_range hf).subset_connectedComponent
    (x:=(1:(↥M)ˣ)) ⟨0,he⟩ (Set.mem_range_self t)
  exact ⟨⟨f t,ht⟩,rfl⟩

def ofClosed [FiniteDimensional ℝ V] (K : Body V) (hk : IsCompact K.K)
    (hc : IsClosed S) (h₁ : (1 : V →L[ℝ] V) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hv : ∀ a ∈ S, ∀ x ∈ K.K, a x ∈ K.K) : LocalGroup S :=
  ofCompact S (compact_channels S K hk hc hv) h₁ hm


section Action

variable {S} (H : LocalGroup S)

theorem inverse (g : H.G) (x : V) : H.op g (H.op g⁻¹ x) = x := by
  change (H.op g * H.op g⁻¹) x = x
  rw [← H.act,mul_inv_cancel,H.unit]
  rfl

def gate (K : Body V) (hv : ∀ a ∈ S, ∀ x ∈ K.K, a x ∈ K.K) (g : H.G) : Gate K where
  U :=
    { (H.op g).toLinearMap with
      invFun := H.op g⁻¹
      left_inv := fun x => by simpa using H.inverse g⁻¹ x
      right_inv := H.inverse g }
  fwd := hv _ (H.valid g) _
  back := hv _ (H.valid g⁻¹) _

include H in
theorem orbit_motion [FiniteDimensional ℝ V] (hc : IsClosed S)
    (h₁ : (1 : V →L[ℝ] V) ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (L : ℝ → V →ₗ[ℝ] V) (x w : V)
    (hs : ∀ t, LinearMap.toContinuousLinearMap (L t) ∈ S)
    (h₀ : L 0 = LinearMap.id) (hf : ∀ z, DifferentiableAt ℝ (fun t => L t z) 0)
    (hx : HasDerivAt (fun t => L t x) w 0) :
    ∃ c : ℝ → V, c 0 = x ∧ (∀ t, ∃ g : H.G, c t = H.op g x) ∧
      Continuous c ∧ HasDerivAt c w 0 := by
  obtain ⟨c,he,hm,hc,hd⟩ := Flow.exists_motion S hc h₁ hm L x w hs h₀ hf hx
  refine ⟨fun t => c t x, by simp [he], ?_, hc.clm_apply continuous_const, hd⟩
  intro t
  obtain ⟨g,hg⟩ := H.lifts c he hm hc t
  exact ⟨g,by rw [hg]⟩

end Action

end LocalGroup
end Distinctions.Memory
