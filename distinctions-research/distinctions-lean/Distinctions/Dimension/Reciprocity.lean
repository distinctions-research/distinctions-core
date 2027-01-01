module

public import Distinctions.Memory.Registration
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Reciprocity from one retained readout

A right marginal which remains pure forces factorization by `Pair.factor`.
A single nonconstant linear readout on the right, retaining the left, then
suffices to rule out affine dependence of the left output on the right input.
No injectivity of the bilinear product is used.
-/

noncomputable section
namespace Distinctions.Memory.Reciprocity

open Module

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup V] [Module ℝ V]

private theorem unit_rescale {y : W} (hy : y ≠ 0) :
    ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

/-- A constant vector-valued quadratic on a sphere, with one nonzero
linear scalar factor, has zero linear vector factor in dimension at least two. -/
theorem antipodal_constancy (hd : 2 ≤ finrank ℝ W)
    {ℓ : W →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) {T : W →ₗ[ℝ] V} {k : V}
    (h : ∀ y : W, ‖y‖ = 1 → ℓ y • T y = k) : T = 0 := by
  have hk : k = 0 := by
    by_contra hne
    have hinj : Function.Injective ℓ := by
      intro x y he
      by_contra hxy
      have hz := h _ (unit_rescale (sub_ne_zero.mpr hxy))
      rw [map_smul, map_sub, he, sub_self, smul_zero, zero_smul] at hz
      exact hne hz.symm
    have hdim := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at hdim
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (hd.trans hdim)
  have outside (y : W) (hy : ℓ y ≠ 0) : T y = 0 := by
    have hne : y ≠ 0 := fun e => hy (e ▸ map_zero ℓ)
    have hpos := inv_ne_zero (norm_ne_zero_iff.mpr hne)
    have hz := h _ (unit_rescale hne)
    rw [hk, map_smul, map_smul, smul_eq_mul] at hz
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left
      (mul_ne_zero hpos hy))).resolve_left hpos
  obtain ⟨x,hx⟩ : ∃ x : W, ℓ x ≠ 0 := by
    by_contra! hf
    exact hℓ (LinearMap.ext hf)
  apply LinearMap.ext
  intro y
  change T y = 0
  by_cases hy : ℓ y = 0
  · have hz := outside (x+y) (by rwa [map_add, hy, add_zero])
    rwa [map_add, outside x hx, zero_add] at hz
  · exact outside y hy

/-- An affine retained output cannot equal the product of a nonconstant
affine readout probability and a varying affine marginal on the sphere. -/
theorem affine_retention (hd : 2 ≤ finrank ℝ W)
    {ℓ : W →ₗ[ℝ] ℝ} (hℓ : ℓ ≠ 0) {T U : W →ₗ[ℝ] V} {a b : V} {c : ℝ}
    (h : ∀ y : W, ‖y‖ = 1 → b + U y = (c + ℓ y) • (a + T y)) :
    T = 0 := by
  apply antipodal_constancy hd hℓ (k := b - c • a)
  intro y hy
  have hp := h y hy
  have hn := h (-y) (by rwa [norm_neg])
  rw [map_neg, map_neg, map_neg] at hn
  calc
    ℓ y • T y = (1/2 : ℝ) • ((c + ℓ y) • (a + T y) +
      (c + -ℓ y) • (a + -T y)) - c • a := by module
    _ = b - c • a := by rw [← hp, ← hn]; module

variable {J : Type*} [AddCommGroup J] [Module ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H}

/-- For a fixed left input, write the joint output as `z + B y` in
the centered coordinates of the right input. If its right marginal
is pure throughout the sphere and a single retained readout there is
nonconstant, its left marginal is independent of the right input,
even in the interior. This applies in particular to a rotating right
marginal with a calibrated binary readout. -/
theorem left_independent (R : Reader D) (hd : 2 ≤ finrank ℝ W)
    {z : J} {B : W →ₗ[ℝ] J}
    (hmem : ∀ y : W, ‖y‖ = 1 → z + B y ∈ H.K)
    (hpure : ∀ y : W, ‖y‖ = 1 → K.Pure (D.right (z + B y)))
    (hread : R.test.comp (D.right.comp B) ≠ 0) :
    ∀ y : W, D.left (z + B y) = D.left z := by
  have ht : D.left.comp B = 0 := by
    apply affine_retention hd hread (U := R.retain.comp B) (a := D.left z)
      (b := R.retain z) (c := R.test (D.right z))
    intro y hy
    have hz := hmem y hy
    have hf := congrArg R.retain (D.factor hz (hpure y hy))
    rw [R.on_product _ (D.left_mem hz) _ (D.right_mem hz)] at hf
    simpa only [LinearMap.comp_apply, map_add] using hf
  intro y
  have he : D.left (B y) = 0 := LinearMap.congr_fun ht y
  rw [map_add, he, add_zero]

end Distinctions.Memory.Reciprocity
