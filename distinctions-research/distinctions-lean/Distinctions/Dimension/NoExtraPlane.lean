module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
A real argument for the last step of dimension selection.
On a putative orthogonal complement of a rotation triple, the first
rotation cannot have all its frequencies at least the triple frequency.
-/
noncomputable section
namespace Distinctions.Memory.Dimension
open scoped RealInnerProductSpace
open Module Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Skew (X : E →ₗ[ℝ] E) := ∀ a b, ⟪X a,b⟫ = -⟪a,X b⟫

/-- A least-speed real plane for a skew operator with a positive lower bound. -/
theorem least_plane [FiniteDimensional ℝ E] [Nontrivial E]
    (X : E →ₗ[ℝ] E) (hx : Skew X) {μ : ℝ} (hm : 0 < μ)
    (lower : ∀ w, μ * ‖w‖ ≤ ‖X w‖) :
    ∃ (r : ℝ) (u v : E), μ ≤ r ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      X u = r • v ∧ X v = -(r • u) ∧ ∀ w, r * ‖w‖ ≤ ‖X w‖ := by
  letI := FiniteDimensional.proper_rclike ℝ E
  let A := -(X.comp X)
  have hA : A.IsSymmetric := by
    intro x y
    change ⟪-X (X x), y⟫ = ⟪x,-X (X y)⟫
    rw [inner_neg_left,inner_neg_right,hx (X x) y,hx x (X y)]
    simp
  let B := hA.toSelfAdjoint
  have eq (x : E) : B.val.reApplyInnerSelf x = ‖X x‖ ^ 2 := by
    change ⟪-X (X x),x⟫ = _
    rw [inner_neg_left,hx,neg_neg,real_inner_self_eq_norm_sq]
  have hne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u,hu,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hne
    B.val.reApplyInnerSelf_continuous.continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  let r := ‖X u‖
  have hr : μ ≤ r := by simpa [hu1,r] using lower u
  have hrp := hm.trans_le hr
  have hmin' : IsMinOn B.val.reApplyInnerSelf (sphere (0:E) ‖u‖) u := by
    rwa [hu1]
  have hev := B.prop.eq_smul_self_of_isLocalExtrOn (Or.inl hmin'.localize)
  have hxx : -(X (X u)) = (r^2) • u := by
    simpa only [ContinuousLinearMap.rayleighQuotient,eq,hu1,one_pow,div_one,
      RCLike.ofReal_real_eq_id, id_eq] using hev
  refine ⟨r,u,r⁻¹ • X u,hr,hu1,?_,?_,?_,?_⟩
  · rw [norm_smul_of_nonneg (inv_nonneg.mpr hrp.le)]
    exact (inv_mul_cancel₀ hrp.ne')
  · rw [smul_inv_smul₀ hrp.ne']
  · rw [map_smul,neg_eq_iff_eq_neg.mp hxx,smul_neg,smul_smul,sq,inv_mul_cancel_left₀ hrp.ne']
  · intro w
    by_cases hw : w = 0
    · simp [hw]
    have hp := norm_pos_iff.mpr hw
    have he : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
    have hh := hmin (show (‖w‖⁻¹ : ℝ) • w ∈ sphere (0:E) 1 from by simpa using he)
    change B.val.reApplyInnerSelf u ≤ B.val.reApplyInnerSelf (‖w‖⁻¹ • w) at hh
    rw [eq,eq,map_smul,norm_smul_of_nonneg (inv_nonneg.mpr hp.le)] at hh
    have hle : r ≤ ‖w‖⁻¹ * ‖X w‖ := by
      change r ^ 2 ≤ _ at hh
      nlinarith [show 0 ≤ ‖w‖⁻¹ * ‖X w‖ by positivity]
    rw [← div_eq_inv_mul] at hle
    exact (le_div_iff₀ hp).mp hle

/-- A skew triple satisfying the rotation relations has no nontrivial
invariant complement on which X has minimum speed at least μ. -/
theorem no_extra_plane [FiniteDimensional ℝ E] (X Y Z : E →ₗ[ℝ] E)
    (hx : Skew X) (hy : Skew Y) (hz : Skew Z)
    {μ : ℝ} (hm : 0 < μ) (lower : ∀ w, μ * ‖w‖ ≤ ‖X w‖)
    (hxy : ∀ a, X (Y a) - Y (X a) = μ • Z a)
    (hyz : ∀ a, Y (Z a) - Z (Y a) = μ • X a)
    (hzx : ∀ a, Z (X a) - X (Z a) = μ • Y a) :
    Subsingleton E := by
  cases subsingleton_or_nontrivial E with
  | inl h => exact h
  | inr h =>
    letI := h
    obtain ⟨r,u,v,hr,_,hv,huv,hvu,hl⟩ := least_plane X hx hm lower
    let w := Y u + Z v
    let s := Y v - Z u
    have xz (a : E) : X (Z a) = Z (X a) - μ • Y a := by rw [← hzx a,sub_sub_cancel]
    have hw : X w = (r-μ) • s := by
      unfold w s
      rw [map_add,sub_eq_iff_eq_add.mp (hxy u),xz v,
        huv,hvu,map_smul,map_neg,map_smul]
      module
    have hs : X s = -((r-μ) • w) := by
      unfold s w
      rw [map_sub,sub_eq_iff_eq_add.mp (hxy v),xz u,
        huv,hvu,map_neg,map_smul,map_smul]
      module
    have bw := hl w
    have bs := hl s
    rw [hw,norm_smul_of_nonneg (sub_nonneg.mpr hr)] at bw
    rw [hs,norm_neg,norm_smul_of_nonneg (sub_nonneg.mpr hr)] at bs
    have h0 : ‖w‖ + ‖s‖ ≤ 0 := by
      apply le_of_mul_le_mul_left _ hm
      linarith
    have hw0 : Y u = -Z v := eq_neg_of_add_eq_zero_left
      (show w = 0 from norm_eq_zero.mp (by linarith [norm_nonneg w,norm_nonneg s]))
    have hs0 : Y v = Z u := sub_eq_zero.mp
      (show s = 0 from norm_eq_zero.mp (by linarith [norm_nonneg w,norm_nonneg s]))
    have e := hyz u
    rw [← hs0,hw0,map_neg,sub_neg_eq_add,huv] at e
    have q := congrArg (fun a => ⟪a,v⟫) e
    dsimp only at q
    rw [inner_add_left,hy,hz,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv] at q
    exfalso
    nlinarith [mul_pos hm (hm.trans_le hr),sq_nonneg ‖Y v‖,sq_nonneg ‖Z v‖]

end Distinctions.Memory.Dimension
