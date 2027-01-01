module

public import Distinctions.Memory.Interaction
public import Distinctions.Memory.Trace

@[expose] public section

/-!
# From finite circuits with a spectator to a connected interaction

It suffices that each finite step can run with an untouched second
wire. Compactness extends that fact to the limit. The inverse local
motion lifts separately, and the product span makes the lifts inverse.
-/
noncomputable section
namespace Distinctions.Memory.Registration
open Set Branch Module
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D)

/-- Pair channels include the finite circuit on the first wire, and
reversible pairs of channels count as permitted controls. -/
structure Spectator (S : Set (Op J)) : Prop where
  channels : Channels H S
  step : ∀ a ∈ P.steps, ∃ b ∈ S, ∀ x y, b (D.prod x y) = D.prod (a x) y
  units : ∀ g : Gate H, ClosedControls.reversible S g → P.controls.allowed g

variable {S : Set (Op J)}

theorem lift_limit (h : P.Spectator S) {a : Op V} (ha : a ∈ P.limits) :
    ∃ b ∈ S, ∀ x y, b (D.prod x y) = D.prod (a x) y := by
  let F := ⋂ x, ⋂ y, {p : Op V × Op J | p.2 (D.prod x y) = D.prod (p.1 x) y}
  have hf : IsClosed F := isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_snd.clm_apply continuous_const)
      ((D.prod.flip y).continuous_of_finiteDimensional.comp
        (continuous_fst.clm_apply continuous_const))
  have hc := LocalGroup.compact_channels P.limits K P.compact P.channels.closed P.channels.valid
  have hd := LocalGroup.compact_channels S H P.pairCompact h.channels.closed h.channels.valid
  have hw (l : List (Op V)) (hl : ∀ c ∈ l, c ∈ P.steps) :
      ∃ b ∈ S, ∀ x y, b (D.prod x y) = D.prod (l.prod x) y := by
    induction l with
    | nil => exact ⟨1,h.channels.unit,fun _ _ => rfl⟩
    | cons c l ih =>
      obtain ⟨b,hb,he⟩ := h.step c (hl _ (List.mem_cons_self ..))
      obtain ⟨d,hd',he'⟩ := ih (fun _ hm => hl _ (List.mem_cons_of_mem _ hm))
      refine ⟨b*d,h.channels.mul b hb d hd',fun x y => ?_⟩
      change b (d (D.prod x y)) = D.prod (c (l.prod x)) y
      rw [he',he]
  have hs : (P.words : Set (Op V)) ⊆ Prod.fst '' ((P.limits ×ˢ S) ∩ F) := by
    intro c hmem
    obtain ⟨l,hl,rfl⟩ := hmem
    obtain ⟨b,hb,he⟩ := hw l hl
    exact ⟨(l.prod,b),⟨⟨subset_closure (show l.prod ∈ (P.words : Set (Op V)) from ⟨l,hl,rfl⟩),
      hb⟩,mem_iInter₂.mpr he⟩,rfl⟩
  obtain ⟨⟨c,b⟩,⟨⟨_,hb⟩,he⟩,rfl⟩ := closure_minimal hs
    (((hc.prod hd).inter_right hf).image continuous_fst).isClosed ha
  exact ⟨b,hb,mem_iInter₂.mp he⟩

theorem first_wire (h : P.Spectator S) : P.FirstWire := by
  have hl (g : P.motions.G) : P.motions.op g ∈ P.limits := by
    have hm := (P.attainable_iff _).mp (P.motions.valid g) 1 zero_lt_one
    refine closure_mono ?_ hm
    rintro _ ⟨l,hl,rfl⟩
    refine ⟨l,fun b hb => ?_,rfl⟩
    obtain ⟨_,R,hR,W,hW,_,h'⟩ := hl b hb
    exact ⟨R,hR,W,hW,h'⟩
  choose f hf he using fun g => P.lift_limit h (hl g)
  have hi (g : P.motions.G) (z : J) : f g (f g⁻¹ z) = z := by
    suffices (f g).toLinearMap.comp (f g⁻¹).toLinearMap = LinearMap.id from
      LinearMap.congr_fun this z
    apply LinearMap.ext_on P.wiring.spans
    rintro _ ⟨x,y,rfl⟩
    change f g (f g⁻¹ (D.prod x y)) = D.prod x y
    rw [he,he,P.motions.inverse]
  intro g
  let C : Gate H :=
    { U := { (f g).toLinearMap with
             invFun := f g⁻¹
             left_inv := fun x => by simpa only [inv_inv] using hi g⁻¹ x
             right_inv := hi g }
      fwd := h.channels.valid _ (hf g) _
      back := h.channels.valid _ (hf g⁻¹) _ }
  exact ⟨⟨C,h.units C ⟨hf g,hf g⁻¹⟩⟩,he g⟩

/-- A single reader with different residual states forces the identity
component of the permitted pair group to change some product into a
nonproduct. Neither a connected reader nor local transitivity is assumed. -/
theorem trace_interaction (h : P.Spectator S) (hd : 2 ≤ finrank ℝ K.Dir)
    {R : Reader D} (hR : P.access.available R) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K)
    (hr : R.pointer x = R.r) (hs : R.pointer y = R.s)
    (ht : D.left (R.run x) ≠ D.left (R.run y)) :
    ∃ C : P.controls.Carrier, C ∈ connectedComponent (1 : P.controls.Carrier) ∧
      ∃ a ∈ K.K, ∃ b ∈ K.K, let z := C.val.U (D.prod a b)
                            z ≠ D.prod (D.left z) (D.right z) := by
  obtain ⟨Q⟩ := P.ball
  obtain ⟨z,hz,hne⟩ := R.nonproduct Q hd hx hy hr hs ht
  have hn : ¬ K.Full x := by
    intro hm
    have hh := hm.constant R.pointer (fun _ hv => R.pointer_mem hv)
      (by rw [hr]; exact R.yes) hy
    rw [hr,hs] at hh
    exact one_ne_zero (R.hit.symm.trans ((congrArg R.test hh.symm).trans R.miss))
  exact P.interaction (P.first_wire h) hd hR ⟨hx,hn⟩ hr ((Q.sphere z).mpr hz) hne

end Distinctions.Memory.Registration
