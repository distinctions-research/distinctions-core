module

public import Distinctions.Memory.Transfer
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Stability on the memory difference body (What a Memory Must Do §37)

The ambient norm need only agree with the difference-body norm on the
normalization kernel. The inverse estimate uses finite-dimensional
surjectivity instead of a Neumann series.
-/
noncomputable section
namespace Distinctions.Memory

variable {V J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] {K : Body V} {H : Body J}

def Gauge (K : Body V) : Prop :=
  ∀ v, K.u v = 0 → (‖v‖ ≤ 1 ↔ ∃ x ∈ K.K, ∃ y ∈ K.K, v = x-y)

namespace Body

theorem preserves (L : V →ₗ[ℝ] J) (h : ∀ x ∈ K.K, L x ∈ H.K) (v : V) :
    H.u (L v) = K.u v := by
  have he : H.u.comp L = K.u := by
    apply LinearMap.ext_on K.spans
    intro z hz
    rw [LinearMap.comp_apply,H.normed (h z hz),K.normed hz]
  exact LinearMap.congr_fun he v

end Body
namespace Gauge

theorem diff (h : Gauge K) {x y : V} (hx : x ∈ K.K) (hy : y ∈ K.K) : ‖x-y‖ ≤ 1 :=
  (h _ (by rw [map_sub,K.normed hx,K.normed hy,sub_self])).mpr ⟨x,hx,y,hy,rfl⟩

theorem linear_bound (h : Gauge K) (L : V →ₗ[ℝ] J) {a : ℝ}
    (hd : ∀ x ∈ K.K, ∀ y ∈ K.K, ‖L (x-y)‖ ≤ a)
    {v : V} (hv : K.u v = 0) : ‖L v‖ ≤ a * ‖v‖ := by
  by_cases hh : v = 0
  · simp [hh]
  have hp := norm_pos_iff.mpr hh
  obtain ⟨x,hx,y,hy,he⟩ := (h (‖v‖⁻¹ • v) (by simp [hv])).mp (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])
  have hb := hd x hx y hy
  rw [← he,map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp] at hb
  exact hb.trans_eq (mul_comm _ _)

theorem contract (h : Gauge K) (g : Gauge H) (L : V →ₗ[ℝ] J)
    (hl : ∀ x ∈ K.K, L x ∈ H.K) {v : V} (hv : K.u v = 0) : ‖L v‖ ≤ ‖v‖ := by
  simpa using h.linear_bound L (a := 1)
    (fun x hx y hy => by rw [map_sub]; exact g.diff (hl _ hx) (hl _ hy)) hv

theorem round_trip (h : Gauge K) {S T : V →ₗ[ℝ] V} {δ : ℝ}
    (he : ∀ x ∈ K.K, ‖T (S x)-x‖ ≤ δ)
    {v : V} (hv : K.u v = 0) : (1-2*δ)*‖v‖ ≤ ‖T (S v)‖ := by
  let L := T.comp S - LinearMap.id
  have hd (x) (hx : x ∈ K.K) (y) (hy : y ∈ K.K) : ‖L (x-y)‖ ≤ 2*δ := by
    rw [map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (he _ hx) (he _ hy))
  have ha := h.linear_bound L hd hv
  change ‖T (S v)-v‖ ≤ _ at ha
  rw [norm_sub_rev] at ha
  linarith only [ha,norm_sub_norm_le v (T (S v))]

variable [FiniteDimensional ℝ V]

theorem lower (h : Gauge K) {S T : V →ₗ[ℝ] V} (hs : ∀ x ∈ K.K, S x ∈ K.K)
    {δ : ℝ} (hδ : 2*δ < 1) (he : ∀ x ∈ K.K, ‖T (S x)-x‖ ≤ δ)
    {v : V} (hv : K.u v = 0) : (1-2*δ)*‖v‖ ≤ ‖T v‖ := by
  have hin : Function.Injective S := by
    intro x y hxy
    have heq : S (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    have hb : K.u (x-y) = 0 := by rw [← Body.preserves S hs,heq,map_zero]
    have hu := h.round_trip he hb
    rw [heq,map_zero,norm_zero] at hu
    by_contra hn
    exact (not_le.mpr (mul_pos (sub_pos.mpr hδ) (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))) hu
  obtain ⟨w,rfl⟩ := LinearMap.surjective_of_injective hin v
  rw [Body.preserves S hs] at hv
  exact (mul_le_mul_of_nonneg_left (h.contract h S hs hv) (sub_nonneg.mpr hδ.le)).trans
    (h.round_trip he hv)

theorem hidden (h : Gauge K) {S T : V →ₗ[ℝ] V} (hs : ∀ x ∈ K.K, S x ∈ K.K)
    {δ α : ℝ} (hδ : 2*δ < 1) (he : ∀ x ∈ K.K, ‖T (S x)-x‖ ≤ δ)
    {x y r : V} (hx : x ∈ K.K) (hy : y ∈ K.K) (h₁ : ‖T x-r‖ ≤ α) (h₂ : ‖T y-r‖ ≤ α) :
    ‖x-y‖ ≤ 2*α/(1-2*δ) := by
  rw [le_div_iff₀ (sub_pos.mpr hδ),mul_comm,two_mul α]
  have hv : K.u (x-y) = 0 := by rw [map_sub,K.normed hx,K.normed hy,sub_self]
  refine (h.lower hs hδ he hv).trans ?_
  rw [map_sub,← sub_sub_sub_cancel_right _ _ r]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

end Gauge
end Distinctions.Memory
