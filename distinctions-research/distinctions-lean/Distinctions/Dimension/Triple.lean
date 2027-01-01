module

public import Distinctions.Dimension.Peak

@[expose] public section

/-!
# Constructing the three rotation axes

The kernel on the orthogonal complement vanishes by the peak-speed
argument. A slowest rotation plane then produces a cyclic triple.
-/
noncomputable section
namespace Distinctions.Memory.Dimension
open scoped RealInnerProductSpace
open Module Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Data derived from the equivariant and infinitesimal identities. -/
structure Axes (j : E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop where
  skew : ∀ x, Skew (j x)
  swap : ∀ x y, j x y = -j y x
  alt : ∀ x, j x x = 0
  comm : ∀ x y z, j x (j y z) - j y (j x z) = j (j x y) z
  axis : ∀ x y, ‖x‖ = 1 → ⟪x,y⟫ = 0 → j x y = 0 → y = 0
  point : ∃ x b, ‖x‖ = 1 ∧ j x b ≠ 0

structure Triple (j : E →ₗ[ℝ] E →ₗ[ℝ] E) where
  x : E
  y : E
  z : E
  μ : ℝ
  pos : 0 < μ
  nx : ‖x‖ = 1
  ny : ‖y‖ = 1
  nz : ‖z‖ = 1
  xy : ⟪x,y⟫ = 0
  xz : ⟪x,z⟫ = 0
  yz : ⟪y,z⟫ = 0
  rotX : j x y = μ • z
  rotY : j y z = μ • x
  rotZ : j z x = μ • y
  lower : ∀ w, ⟪x,w⟫ = 0 → μ * ‖w‖ ≤ ‖j x w‖

variable {j : E →ₗ[ℝ] E →ₗ[ℝ] E}

theorem axes_of_slices [FiniteDimensional ℝ E] (hne : j ≠ 0) (hsk : ∀ x, Skew (j x))
    (ht : Transitive j) {S : Set (E →ₗ[ℝ] E)} (hs : ∀ A ∈ S, slice_identity j A)
    (hj : ∀ x, j x ∈ Submodule.span ℝ S) : Axes j := by
  have hi : Function.Injective j := by
    apply injective_of_transitive hne
    intro x y hx hy
    obtain ⟨U,hU,he⟩ := ht x y hx hy
    exact ⟨U.toLinearEquiv,hU,he⟩
  refine ⟨hsk,bracket_swap hs hj hi,bracket_alternating hs hj hi,?_,?_,?_⟩
  · intro x y z
    rw [bracket_commutator hs hj]
    rfl
  · obtain ⟨c,hc,hpeak⟩ := peak_exists hne ht
    intro x y hx hy hxy
    apply axis_trivial hc hpeak hsk hx hy
    intro b
    have e := bracket_commutator hs hj x y
    rw [hxy,map_zero,eq_comm,sub_eq_zero] at e
    exact LinearMap.congr_fun e.symm b
  · obtain ⟨a,b,hb⟩ : ∃ a b, j a b ≠ 0 := by
      by_contra! h
      exact hne (LinearMap.ext fun a => LinearMap.ext fun b => h a b)
    have ha : a ≠ 0 := by rintro rfl; simp at hb
    refine ⟨‖a‖⁻¹ • a,b,?_,?_⟩
    · rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
    · rw [map_smul,LinearMap.smul_apply]
      exact smul_ne_zero (by positivity) hb

private theorem slowest [FiniteDimensional ℝ E] [Nontrivial E] (A : E →ₗ[ℝ] E)
    (hA : Skew A) (hinj : ∀ v, A v = 0 → v = 0) :
    ∃ (μ : ℝ) (u v : E), 0 < μ ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      A u = μ • v ∧ A v = -(μ • u) ∧ ∀ w, μ * ‖w‖ ≤ ‖A w‖ := by
  letI := FiniteDimensional.proper_rclike ℝ E
  have hne : (sphere (0:E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hne
    A.continuous_of_finiteDimensional.norm.continuousOn
  have hp : 0 < ‖A v‖ := by
    apply norm_pos_iff.mpr
    intro h
    rw [hinj v h] at hv
    simp at hv
  have lower (w : E) : ‖A v‖ * ‖w‖ ≤ ‖A w‖ := by
    by_cases hw : w = 0
    · simp [hw]
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have h : ‖A v‖ ≤ ‖A (‖w‖⁻¹ • w)‖ :=
      hmin (show ‖w‖⁻¹ • w ∈ sphere (0:E) 1 from by simpa using hu)
    rw [map_smul,norm_smul_of_nonneg (by positivity),← div_eq_inv_mul] at h
    exact (le_div_iff₀ (norm_pos_iff.mpr hw)).mp h
  obtain ⟨μ,y,z,hμ,h⟩ := least_plane A hA hp lower
  exact ⟨μ,y,z,hp.trans_le hμ,h⟩

theorem Axes.triple [FiniteDimensional ℝ E] (h : Axes j) : Nonempty (Triple j) := by
  obtain ⟨x,b,hx,hb⟩ := h.point
  let U := LinearMap.ker (innerSL ℝ x).toLinearMap
  have horth (v : E) : ⟪x,j x v⟫ = 0 := by
    have h1 := h.skew x x v
    rw [h.alt,inner_zero_left] at h1
    exact neg_eq_zero.mp h1.symm
  have hmem (v : E) : j x v ∈ U := horth v
  letI : Nontrivial U := ⟨⟨⟨j x b,hmem b⟩,0,fun e => hb (congrArg Subtype.val e)⟩⟩
  let A := (j x).restrict (show ∀ w ∈ U, j x w ∈ U from fun w _ => hmem w)
  have hk : Skew A := fun a b => h.skew x a b
  have hi (v : U) (e : A v = 0) : v = 0 :=
    Subtype.ext (h.axis x v hx v.property (congrArg Subtype.val e))
  obtain ⟨μ,y,z,hμ,hy,hz,hyz,hzy,hl⟩ := slowest A hk hi
  have hh : j x y = μ • (z:E) := congrArg Subtype.val hyz
  have hh' : j x z = -(μ • (y:E)) := congrArg Subtype.val hzy
  have hxy : ⟪(y:E),(z:E)⟫ = 0 := by
    have hn := h.skew x y y
    rw [hh,real_inner_smul_left,real_inner_smul_right,real_inner_comm (y:E) (z:E)] at hn
    apply (mul_eq_zero.mp (show μ * ⟪(y:E),(z:E)⟫ = 0 by linarith)).resolve_left hμ.ne'
  refine ⟨x,y,z,μ,hμ,hx,hy,hz,y.property,z.property,hxy,hh,?_,?_,fun w hw => hl ⟨w,hw⟩⟩
  · apply sub_eq_zero.mp
    apply h.axis x _ hx
    · have hx' : j y x = -(μ • (z:E)) := by rw [h.swap _ x,hh]
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,
        real_inner_comm _ x,h.skew y,hx',inner_neg_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,show ‖(z:E)‖ = 1 from hz]
      ring
    · have e := h.comm x y z
      rw [hh,hh',map_neg,map_smul,h.alt,smul_zero,neg_zero,sub_zero,map_smul,
        LinearMap.smul_apply,h.alt,smul_zero] at e
      rw [map_sub,e,map_smul,h.alt,smul_zero,sub_zero]
  · rw [h.swap _ x,hh',neg_neg]

end Distinctions.Memory.Dimension
