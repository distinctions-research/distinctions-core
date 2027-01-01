module

public import Distinctions.Dimension.Triple

@[expose] public section

/-!
# Conditional dimension selection from marginal slice data

Given a nonzero equivariant family of skew operators with the stated
slice identities, the response space has exactly three dimensions.
The kernel, rotation triple, speed bound and invariant complement are
all constructed. The remaining operational question is to produce the
family and the slice hypotheses for a registration experiment.
-/
noncomputable section
namespace Distinctions.Memory.Dimension
open scoped RealInnerProductSpace
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {j : E →ₗ[ℝ] E →ₗ[ℝ] E}

namespace Triple
variable (T : Triple j)

def coords : E →ₗ[ℝ] ℝ × ℝ × ℝ :=
  (innerSL ℝ T.x).toLinearMap.prod
    ((innerSL ℝ T.y).toLinearMap.prod (innerSL ℝ T.z).toLinearMap)

theorem surjective : Function.Surjective T.coords := by
  rintro ⟨a,b,c⟩
  refine ⟨a • T.x + b • T.y + c • T.z,?_⟩
  let w := a • T.x + b • T.y + c • T.z
  change (⟪T.x,w⟫, ⟪T.y,w⟫, ⟪T.z,w⟫) = (a,b,c)
  simp only [w,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    T.nx,T.ny,T.nz,T.xy,T.xz,T.yz,real_inner_comm T.x T.y,
    real_inner_comm T.x T.z,real_inner_comm T.y T.z]
  simp [T.xy,T.xz,T.yz]

abbrev rest := LinearMap.ker T.coords

theorem mem_rest {w : E} :
    w ∈ T.rest ↔ ⟪T.x,w⟫ = 0 ∧ ⟪T.y,w⟫ = 0 ∧ ⟪T.z,w⟫ = 0 := by
  change (⟪T.x,w⟫,⟪T.y,w⟫,⟪T.z,w⟫) = ((0:ℝ),0,0) ↔ _
  simp

variable (h : Axes j)
include h

private theorem invX (w : E) (hw : w ∈ T.rest) : j T.x w ∈ T.rest := by
  obtain ⟨_,hy,hz⟩ := T.mem_rest.mp hw
  apply T.mem_rest.mpr
  have hzx : j T.x T.z = -(T.μ • T.y) := by rw [h.swap _ T.z,T.rotZ]
  simp only [real_inner_comm (j T.x w),h.skew T.x w,hzx,h.alt,T.rotX,
    inner_zero_right,inner_neg_right,real_inner_smul_right,real_inner_comm T.y w,
    real_inner_comm T.z w,hy,hz,mul_zero,neg_zero,and_self]

private theorem invY (w : E) (hw : w ∈ T.rest) : j T.y w ∈ T.rest := by
  obtain ⟨hx,_,hz⟩ := T.mem_rest.mp hw
  apply T.mem_rest.mpr
  have hyx : j T.y T.x = -(T.μ • T.z) := by rw [h.swap _ T.x,T.rotX]
  simp only [real_inner_comm (j T.y w),h.skew T.y w,hyx,h.alt,T.rotY,
    inner_zero_right,inner_neg_right,real_inner_smul_right,real_inner_comm T.x w,
    real_inner_comm T.z w,hx,hz,mul_zero,neg_zero,and_self]

private theorem invZ (w : E) (hw : w ∈ T.rest) : j T.z w ∈ T.rest := by
  obtain ⟨hx,hy,_⟩ := T.mem_rest.mp hw
  apply T.mem_rest.mpr
  have hzy : j T.z T.y = -(T.μ • T.x) := by rw [h.swap _ T.y,T.rotY]
  simp only [real_inner_comm (j T.z w),h.skew T.z w,hzy,h.alt,T.rotZ,
    inner_zero_right,inner_neg_right,real_inner_smul_right,real_inner_comm T.x w,
    real_inner_comm T.y w,hx,hy,mul_zero,neg_zero,and_self]

theorem trivial_rest [FiniteDimensional ℝ E] : Subsingleton T.rest := by
  let X := (j T.x).restrict (T.invX h)
  let Y := (j T.y).restrict (T.invY h)
  let Z := (j T.z).restrict (T.invZ h)
  apply no_extra_plane X Y Z (fun a b => h.skew T.x a b) (fun a b => h.skew T.y a b)
    (fun a b => h.skew T.z a b) T.pos (fun w => T.lower w (T.mem_rest.mp w.property).1)
  · intro a
    have e := h.comm T.x T.y a
    rw [T.rotX,map_smul,LinearMap.smul_apply] at e
    exact Subtype.ext e
  · intro a
    have e := h.comm T.y T.z a
    rw [T.rotY,map_smul,LinearMap.smul_apply] at e
    exact Subtype.ext e
  · intro a
    have e := h.comm T.z T.x a
    rw [T.rotZ,map_smul,LinearMap.smul_apply] at e
    exact Subtype.ext e

theorem bijective [FiniteDimensional ℝ E] : Function.Bijective T.coords := by
  letI := T.trivial_rest h
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),T.surjective⟩
  intro w hw
  exact congrArg Subtype.val (Subsingleton.elim (⟨w,hw⟩ : T.rest) 0)

end Triple

/-- Direct dimension selection from a nonzero skew intertwiner. -/
theorem dimension_three [FiniteDimensional ℝ E] (j : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hne : j ≠ 0) (hsk : ∀ x, Skew (j x))
    (ht : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ U : E ≃ₗᵢ[ℝ] E, U x = y ∧ ∀ a b, U (j a b) = j (U a) (U b))
    (S : Set (E →ₗ[ℝ] E)) (hs : ∀ A ∈ S, slice_identity j A)
    (hj : ∀ x, j x ∈ Submodule.span ℝ S) : finrank ℝ E = 3 := by
  have h := axes_of_slices hne hsk ht hs hj
  obtain ⟨T⟩ := h.triple
  rw [(LinearEquiv.ofBijective T.coords (T.bijective h)).finrank_eq]
  simp [Module.finrank_prod]

end Distinctions.Memory.Dimension
