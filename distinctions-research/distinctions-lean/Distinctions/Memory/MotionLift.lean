module

public import Distinctions.Memory.Interaction

@[expose] public section

/-!
# Lifting the whole one-parameter group to a named port

On physical pair controls, evaluation on products is a continuous
injection of a compact space into a Hausdorff space. Hence a lift
specified on products inherits continuity as well as the group law.
-/

noncomputable section
namespace Distinctions.Memory.Registration
open Branch

variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D)

theorem lift_flow (hw : P.FirstWire) (c : ℝ → Op V)
    (hc : Continuous c) (h₀ : c 0 = 1)
    (hm : ∀ t, c t ∈ P.attainable) (hadd : ∀ s t, c (s+t) = c s * c t) :
    ∃ f : ℝ → P.controls.Carrier, Continuous f ∧ f 0 = 1 ∧
      (∀ s t, f (s+t) = f s * f t) ∧
      ∀ t x y, (f t).val.U (D.prod x y) = D.prod (c t x) y := by
  have hs (t : ℝ) : c t ∈ P.attainable ∧ c t * c (-t) = 1 :=
    ⟨hm t,by rw [← hadd, add_neg_cancel, h₀]⟩
  have hl (t : ℝ) : ∃ C : P.controls.Carrier,
      ∀ x y, C.val.U (D.prod x y) = D.prod (c t x) y := by
    obtain ⟨g,hg⟩ := P.motions.lifts c h₀ hs hc t
    rw [← hg]
    exact hw g
  choose f hf using hl
  let E (C : P.controls.Carrier) (v : V × V) := C.val.U (D.prod v.1 v.2)
  have hi : Function.Injective E := by
    intro C W he
    apply Subtype.ext
    apply Gate.eq_of_apply
    have he' : C.val.U.toLinearMap = W.val.U.toLinearMap := by
      apply LinearMap.ext_on P.wiring.spans
      rintro _ ⟨x,y,rfl⟩
      exact congrFun he (x,y)
    exact LinearMap.congr_fun he'
  refine ⟨f,?_,?_,?_,hf⟩
  · letI := P.controls.compact P.pairCompact
    have hE : Continuous E := continuous_pi fun v =>
      P.controls.embedding.continuous.fst.clm_apply (continuous_const (y:=D.prod v.1 v.2))
    apply (hE.isClosedEmbedding hi).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro v
    simp only [Function.comp_apply,E,hf]
    exact (D.prod.flip v.2).continuous_of_finiteDimensional.comp
      (hc.clm_apply continuous_const)
  · apply hi
    funext v
    change (f 0).val.U (D.prod v.1 v.2) = D.prod v.1 v.2
    rw [hf,h₀]
    rfl
  · intro s t
    apply hi
    funext v
    change (f (s+t)).val.U (D.prod v.1 v.2) =
      (f s).val.U ((f t).val.U (D.prod v.1 v.2))
    rw [hf,hf,hf,hadd]
    rfl

end Distinctions.Memory.Registration
