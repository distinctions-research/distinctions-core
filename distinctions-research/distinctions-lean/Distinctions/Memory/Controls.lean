module

public import Distinctions.Memory.BranchSelector
public import Distinctions.Memory.CriticalConstrained

@[expose] public section

/-! # Forward and inverse matrices of the pair gates

The group parameters need no differential structure. In ambient
matrix coordinates right translation is a linear operation.
-/
noncomputable section
namespace Distinctions.Memory
open Branch Set
variable {J G : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  [Group G] [TopologicalSpace G] {H : Body J}

structure Controls (G : Type*) [Group G] [TopologicalSpace G] (H : Body J) where
  gate : G → Gate H
  unit : ∀ z, (gate 1).U z = z
  act : ∀ g h z, (gate (g*h)).U z = (gate g).U ((gate h).U z)
  continuous : Continuous fun g => Reader.point (gate g)

namespace Controls
variable (A : Controls G H)

def pair (g : G) := Reader.point (A.gate g)

def right (g : G) : Op J × Op J →ₗ[ℝ] Op J × Op J where
  toFun p := (p.1.comp (A.pair g).1, (A.pair g).2.comp p.2)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

theorem right_continuous (z : Op J × Op J) : Continuous (fun g => A.right g z) :=
  (continuous_const.clm_comp A.continuous.fst).prodMk
    (A.continuous.snd.clm_comp continuous_const)

theorem right_pair (g h : G) : A.right g (A.pair h) = A.pair (h*g) := by
  apply Prod.ext
  · ext x
    exact (A.act h g x).symm
  · ext x
    apply (A.gate (h*g)).U.injective
    change (A.gate (h*g)).U ((A.gate g).U.symm ((A.gate h).U.symm x)) =
      (A.gate (h*g)).U ((A.gate (h*g)).U.symm x)
    rw [A.act,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

theorem right_injective (g : G) : Function.Injective (A.right g) := by
  intro z w h
  apply Prod.ext
  · ext x
    obtain ⟨u,rfl⟩ := (A.gate g).U.surjective x
    exact congrArg (fun a : Op J × Op J => a.1 u) h
  · ext x
    exact (A.gate g).U.symm.injective (congrArg (fun a : Op J × Op J => a.2 x) h)

theorem right_mem (g : G) (z : Op J × Op J) (h : A.right g z = A.pair 1) :
    z ∈ range A.pair :=
  ⟨g⁻¹, A.right_injective g (by rw [A.right_pair,inv_mul_cancel,h])⟩

theorem point_injective : Function.Injective (Reader.point (H:=H)) := by
  rintro ⟨u,hu,hv⟩ ⟨w,hw,hz⟩ h
  have eq : u = w := LinearEquiv.ext fun x => congrArg (fun a : Op J × Op J => a.1 x) h
  cases eq
  rfl

theorem lift {c : ℝ → Op J × Op J} {W : Gate H}
    (h₀ : c 0 = Reader.point W) (hd : DifferentiableAt ℝ c 0) (hc : ∀ t, c t ∈ range A.pair) :
    ∃ (C : ℝ → Gate H) (F B : Op J), C 0 = W ∧
      (∀ t, C t ∈ range A.gate) ∧ (∀ t, c t = Reader.point (C t)) ∧
      HasDerivAt (Reader.moving C) F 0 ∧ HasDerivAt (Reader.undo C) B 0 := by
  choose g hg using hc
  refine ⟨fun t => A.gate (g t),deriv (fun t => (c t).1) 0,deriv (fun t => (c t).2) 0,
    point_injective ((hg 0).trans h₀),fun t => ⟨g t,rfl⟩,fun t => (hg t).symm,?_,?_⟩
  · exact hd.fst.hasDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      congrArg Prod.fst (hg t))
  · exact hd.snd.hasDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
      congrArg Prod.snd (hg t))

end Controls
end Distinctions.Memory
