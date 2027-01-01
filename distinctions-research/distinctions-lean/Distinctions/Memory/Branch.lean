module

public import Distinctions.Memory.Tangent
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# An analytic answer near a rank-one filter

What a Memory Must Do §11. Instead of introducing a second unknown
for the eigenvalue, recover it as u(Mv). Keeping M as a coordinate,
invert the residual (M, u(Mv)v − Mv). At a normalized rank-one filter
its derivative is triangular with both diagonal blocks equal to I.
No choice of eigenvectors at arbitrary gates is required.
-/

noncomputable section

namespace Distinctions.Memory.Branch
open Filter Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

variable (u : V →L[ℝ] ℝ) (M : Op V) (x : V) (e : V →L[ℝ] ℝ)

def residual (z : Op V × V) : Op V × V :=
  (z.1, u (z.1 z.2) • z.2 - z.1 z.2)

theorem regular (z : Op V × V) : ContDiffAt ℝ ω (residual u) z := by
  have ha : ContDiffAt ℝ ω (fun w : Op V × V => w.1 w.2) z :=
    contDiffAt_fst.clm_apply contDiffAt_snd
  exact contDiffAt_fst.prodMk (((u.contDiff.contDiffAt.comp z ha).smul contDiffAt_snd).sub ha)

variable (hx : u x = 1) (he : e x = 1) (hr : ∀ v, M v = e v • x)
include hx he hr

theorem at_filter : residual u (M,x) = (M,0) := by
  simp [residual,hr,he,hx]

theorem triangular (z : Op V × V) :
    fderiv ℝ (residual u) (M,x) z = (z.1, z.2 + u (z.1 x) • x - z.1 x) := by
  have ha := hasFDerivAt_fst (𝕜:=ℝ) (p:=(M,x))
  have hb := hasFDerivAt_snd (𝕜:=ℝ) (p:=(M,x))
  have hc := ha.clm_apply hb
  have hd := ha.prodMk (((u.hasFDerivAt.comp (M,x) hc).smul hb).sub hc)
  rw [show fderiv ℝ (residual u) (M,x) = _ from hd.fderiv]
  change (z.1, u (M x) • z.2 + u (M z.2 + z.1 x) • x - (M z.2 + z.1 x)) = _
  simp only [hr,he,one_smul,hx,map_add,map_smul,smul_eq_mul,mul_one,add_smul]
  congr 1
  abel

variable [FiniteDimensional ℝ V]

theorem invertible :
    ∃ A : (Op V × V) ≃L[ℝ] (Op V × V),
      HasFDerivAt (residual u) (A : (Op V × V) →L[ℝ] (Op V × V)) (M,x) := by
  let D := fderiv ℝ (residual u) (M,x)
  have hi : Function.Injective D := by
    rintro ⟨p,v⟩ ⟨q,w⟩ h
    simp only [D,triangular u M x e hx he hr,Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    simp only [sub_left_inj,add_left_inj] at h
    rw [h]
  refine ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap hi).toContinuousLinearEquiv, ?_⟩
  exact ((regular u (M,x)).differentiableAt (by simp)).hasFDerivAt


omit hx he hr [FiniteDimensional ℝ V] in
/-- Use only the output direction, even if its neighbor's effect changes.
The normalization and nonzero eigenvalue fix the direction uniquely. -/
theorem matching {v : V} {p : ℝ} (hn : u v = 1) (hp : p ≠ 0)
    (hv : M v = p • v) (hu : u x = 1) (hrank : ∀ z, M z = e z • x) : v = x := by
  have hh := (hv.symm.trans (hrank v))
  have h := congrArg u hh
  simp only [map_smul,smul_eq_mul,hn,hu,mul_one] at h
  exact (smul_right_injective V hp) (by dsimp only; rw [hh,h])

/-- The normalized continuation is analytic in all matrix entries. Local
uniqueness is joint in the matrix and vector. A second calibrated reader
need not have an answer close to x for the matching lemma to apply. -/
theorem exists_analytic_unique :
    ∃ ξ : Op V → V, AnalyticAt ℝ ξ M ∧ ξ M = x ∧
      (∀ᶠ N in 𝓝 M, u (ξ N) = 1 ∧ u (N (ξ N)) ≠ 0 ∧
        N (ξ N) = u (N (ξ N)) • ξ N) ∧
      ∀ᶠ z : Op V × V in 𝓝 (M,x),
        ∀ a : ℝ, u z.2 = 1 → z.1 z.2 = a • z.2 → z.2 = ξ z.1 := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨A,hA⟩ := invertible u M x e hx he hr
  have hc := regular u (M,x)
  have hn : (1 : WithTop ℕ∞) ≤ ω := by simp
  let g := hc.localInverse hA hn
  have h₀ := at_filter u M x e hx he hr
  have hg : ContDiffAt ℝ ω g (M,0) := h₀ ▸ hc.to_localInverse hA hn
  have hg₀ : g (M,0) = (M,x) := h₀ ▸ hc.localInverse_apply_image hA hn
  have hs := hc.hasStrictFDerivAt' hA hn
  have hl : ∀ᶠ z in 𝓝 (M,x), g (residual u z) = z := hs.eventually_left_inverse
  have hright : ∀ᶠ z in 𝓝 (M,0), residual u (g z) = z := by
    rw [← h₀]
    exact hs.eventually_right_inverse
  let ξ (N : Op V) := (g (N,0)).2
  have hi : ContDiffAt ℝ ω (fun N : Op V => (N,(0:V))) M :=
    contDiffAt_id.prodMk contDiffAt_const
  have hξ : ContDiffAt ℝ ω ξ M := (hg.comp M hi).snd
  have hm : ξ M = x := congrArg Prod.snd hg₀
  refine ⟨ξ,hξ.analyticAt,hm,?_,?_⟩
  · have heig : ContDiffAt ℝ ω (fun N : Op V => u (N (ξ N))) M :=
      u.contDiff.contDiffAt.comp M (contDiffAt_id.clm_apply hξ)
    have hnz := heig.continuousAt.eventually_ne (y:=0) (by simp [hm,hr,he,hx])
    filter_upwards [hi.continuousAt.eventually hright,hnz] with N hN hp
    have hs₁ : (g (N,0)).1 = N := congrArg Prod.fst hN
    have hs₂ : u ((g (N,0)).1 (ξ N)) • ξ N - (g (N,0)).1 (ξ N) = 0 :=
      congrArg Prod.snd hN
    rw [hs₁,sub_eq_zero] at hs₂
    refine ⟨?_,hp,hs₂.symm⟩
    have h := congrArg u hs₂
    rw [map_smul,smul_eq_mul] at h
    exact mul_left_cancel₀ hp (h.trans (mul_one _).symm)
  · filter_upwards [hl] with z hz
    intro a hv hv'
    have heq : residual u z = (z.1,0) := by simp [residual,hv',hv]
    rw [heq] at hz
    exact congrArg Prod.snd hz.symm

theorem exists_analytic :
    ∃ ξ : Op V → V, AnalyticAt ℝ ξ M ∧ ξ M = x ∧
      ∀ᶠ N in 𝓝 M, u (ξ N) = 1 ∧ u (N (ξ N)) ≠ 0 ∧
        N (ξ N) = u (N (ξ N)) • ξ N := by
  obtain ⟨ξ,h,hx',hN,_⟩ := exists_analytic_unique u M x e hx he hr
  exact ⟨ξ,h,hx',hN⟩

end Distinctions.Memory.Branch
