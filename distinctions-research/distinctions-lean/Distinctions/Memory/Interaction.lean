module

public import Distinctions.Memory.Geometry

@[expose] public section

/-!
# A connected interaction from a possibly disconnected reader

What a Memory Must Do §12. Assume the connected local motions are
available on the first port with a spectator on the second. Pointwise
availability suffices. The product span makes any choice of lifts
continuous and forces its value at the identity. Conjugating this
connected family by the reader reaches the specified nonproduct output.
-/

noncomputable section
namespace Distinctions.Memory.Registration
open Set Branch Module

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D)

/-- Availability on one named wire, with no continuity or group
hypothesis on the lift. -/
def FirstWire : Prop :=
  ∀ g : P.motions.G, ∃ C : P.controls.Carrier, ∀ x y,
    C.val.U (D.prod x y) = D.prod (P.motions.op g x) y

private theorem wire_continuous (f : P.motions.G → P.controls.Carrier)
    (hf : ∀ g x y, (f g).val.U (D.prod x y) = D.prod (P.motions.op g x) y) :
    Continuous (fun g => (P.controls.point (f g)).1) := by
  have hz (z : J) : Continuous (fun g => (f g).val.U z) := by
    have hm : z ∈ Submodule.span ℝ {p | ∃ x y : V, p = D.prod x y} := by
      rw [P.wiring.spans]
      trivial
    induction hm using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨x,y,rfl⟩ := hp
      simp only [hf]
      exact (D.prod.flip y).continuous_of_finiteDimensional.comp
        (P.motions.continuous.clm_apply continuous_const)
    | zero => simp only [map_zero]; exact continuous_const
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul r x _ hx => simpa only [map_smul] using hx.const_smul r
  let b := finBasis ℝ J
  let E : (Fin (finrank ℝ J) → J) →ₗ[ℝ] Op J :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (b.constr ℝ).toLinearMap
  let p (g : P.motions.G) (i : Fin (finrank ℝ J)) := (f g).val.U (b i)
  have hp : Continuous p := continuous_pi fun i => hz _
  have he : (fun g => (P.controls.point (f g)).1) = E ∘ p := by
    funext g
    change _ = LinearMap.toContinuousLinearMap
      (b.constr ℝ (fun i => (f g).val.U.toLinearMap (b i)))
    rw [b.constr_self]
    rfl
  rw [he]
  exact E.continuous_of_finiteDimensional.comp hp

/-- The forward and inverse matrices vary continuously together. -/
theorem wire_lift (hw : P.FirstWire) :
    ∃ f : P.motions.G → P.controls.Carrier, Continuous f ∧ f 1 = 1 ∧
      ∀ g x y, (f g).val.U (D.prod x y) = D.prod (P.motions.op g x) y := by
  choose f hf using hw
  refine ⟨f,?_,?_,hf⟩
  · apply P.controls.embedding.isInducing.continuous_iff.mpr
    have hi (g : P.motions.G) (x y : V) :
        ((f g)⁻¹).val.U (D.prod x y) = D.prod (P.motions.op (g⁻¹) x) y := by
      apply (f g).val.U.injective
      change (f g).val.U ((f g).val.U.symm (D.prod x y)) = _
      rw [LinearEquiv.apply_symm_apply,hf,P.motions.inverse]
    have hc : Continuous (fun g => (P.controls.point ((f g)⁻¹)).1) := by
      have h := P.wire_continuous (fun g => (f (g⁻¹))⁻¹) (fun g x y => by
        simpa only [inv_inv] using hi g⁻¹ x y)
      simpa only [Function.comp_def,inv_inv] using h.comp continuous_inv
    exact (P.wire_continuous f hf).prodMk hc
  · apply Subtype.ext
    apply Gate.eq_of_apply
    have he : (f 1).val.U.toLinearMap = LinearMap.id := by
      apply LinearMap.ext_on P.wiring.spans
      rintro _ ⟨x,y,rfl⟩
      change (f 1).val.U (D.prod x y) = D.prod x y
      rw [hf,P.motions.unit]
      rfl
    exact LinearMap.congr_fun he

/-- The calibrated pair supplies a physical product input to the
conjugated gate. The reader itself may lie in any component. -/
theorem interaction (hw : P.FirstWire) (hd : 2 ≤ finrank ℝ K.Dir)
    {R : Reader D} (hR : P.access.available R)
    {x y : V} (hx : x ∈ K.K ∧ ¬K.Full x) (hr : R.pointer x = R.r)
    (hy : y ∈ K.K ∧ ¬K.Full y)
    (hne : R.run y ≠ D.prod (D.left (R.run y)) (D.right (R.run y))) :
    ∃ C : P.controls.Carrier, C ∈ connectedComponent (1 : P.controls.Carrier) ∧
      ∃ a ∈ K.K, ∃ b ∈ K.K, let z := C.val.U (D.prod a b)
                            z ≠ D.prod (D.left z) (D.right z) := by
  obtain ⟨f,hc,h₁,hf⟩ := P.wire_lift hw
  obtain ⟨g,hg⟩ := P.transitive_small P.motions hd hx hy
  let A : P.controls.Carrier := ⟨R.gate,P.permitted _ hR⟩
  let c (t : P.motions.G) := A * f t * A⁻¹
  have hcont : Continuous c := (continuous_const.mul hc).mul continuous_const
  have he : c 1 = 1 := by simp [c,h₁]
  have hm : c g ∈ connectedComponent (1 : P.controls.Carrier) :=
    (isPreconnected_range hcont).subset_connectedComponent ⟨1,he⟩ (mem_range_self g)
  refine ⟨c g,hm,D.left (R.run x),D.left_mem (R.run_mem hx.1),R.r,R.yes.1,?_⟩
  have hxy : (c g).val.U (D.prod (D.left (R.run x)) R.r) = R.run y := by
    rw [← R.yes_product hx.1 hr]
    change R.gate.U ((f g).val.U (R.gate.U.symm (R.gate.U (D.prod x R.blank)))) = R.run y
    rw [LinearEquiv.symm_apply_apply,hf,hg]
    rfl
  dsimp only
  rw [hxy]
  exact hne

end Distinctions.Memory.Registration
