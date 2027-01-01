module

public import Distinctions.Probe.RemoteEffects
public import Distinctions.Probe.Alice
public import Distinctions.Comparison.Subkernel

@[expose] public section

/-!
# Finite-rank binary reconstruction, One Local Probe §§8–9

The aggregate kernel provides a real cyclic space with a unit blank.
Each remote outcome is represented on that same space. Binary Alice
measurements then reproduce the calibrated joint table. No matrix
commutation is assumed as part of the input data.
-/

noncomputable section
namespace Distinctions.Probe
open Comparison Comparison.Cyclic
open scoped RealInnerProductSpace

variable {G X Y Ω : Type} [Group G] [Fintype Ω]

def Effect {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T : V →ₗ[ℝ] V) :=
  (∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫) ∧ ∀ x, 0 ≤ ⟪x,T x⟫ ∧ ⟪x,T x⟫ ≤ ⟪x,x⟫

/-- One binary effect per Alice setting. The other effect is its
complement. The two joint probabilities are both specified. -/
def FiniteCommuting (mass : Y → Ω → ℝ) (minus : X → Y → Ω → ℝ) (d : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (u : V) (A : X → V →ₗ[ℝ] V) (B : Y → Ω → V →ₗ[ℝ] V),
    Module.finrank ℝ V = d ∧ ‖u‖ = 1 ∧
    (∀ x, Effect (A x)) ∧ (∀ y w, Effect (B y w)) ∧
    (∀ y z, ∑ w, B y w z = z) ∧
    (∀ x y w z, A x (B y w z) = B y w (A x z)) ∧
    ∀ x y w, ⟪u,A x (B y w u)⟫ = minus x y w ∧
      ⟪u,B y w u - A x (B y w u)⟫ = mass y w - minus x y w

namespace ProbeKernels
variable (P : ProbeKernels G Y Ω)

theorem finite_commuting (y₀ : Y) (hl : P.Invariant)
    (hb : BddAbove (gramRanks (P.response y₀))) (g : X → G)
    (mass : Y → Ω → ℝ) (minus : X → Y → Ω → ℝ)
    (hm : ∀ y w, P.K y w 1 1 = mass y w)
    (hc : ∀ x y w, (P.K y w 1 1 - P.K y w 1 (g x)) / 2 = minus x y w) :
    ∃ d, IsGreatest (gramRanks (P.response y₀)) d ∧ FiniteCommuting mass minus d := by
  let f := P.response y₀
  have h : PositiveKernel f := P.response_positive y₀ (hl y₀)
  have h₁ : f 1 = 1 := P.normalized y₀ 1
  haveI : FiniteDimensional ℝ (space f) := (h.finite_span_iff h₁).mpr hb
  have hp (y : Y) (w : Ω) := fun (ι : Type) [Fintype ι] (l : ι → G) => P.resolved_positive y w l
  have hr (y : Y) (w : Ω) := P.remainder_positive y₀ hl y w
  choose B he using fun y w => subkernel_operator h₁ h hb (P.K y w) (hp y w) (hr y w)
  have hs (y : Y) (w : Ω) (i j : G) : P.K y w i j = P.K y w j i := by
    let l : Bool → G := fun b => if b then i else j
    exact (P.resolved_positive y w l).symm true false
  have had y w := hermitian h (B y w) (he y w) (hs y w)
  have hcom (y : Y) (w : Ω) (a : G) (z : space f) :
      act f a (B y w z) = B y w (act f a z) :=
    (commuting (B y w) (he y w) (hl y w) a z).symm
  have hu (y : Y) (w : Ω) (z : space f) : row h z (B y w z) ≤ row h z z := by
    have hm' (i j : G) : eval f i (((LinearMap.id : space f →ₗ[ℝ] space f) - B y w) (v f j)) =
        f (i⁻¹*j) - P.K y w i j := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, he]
      rfl
    have hu' := effect_nonneg (k:=fun i j => f (i⁻¹*j) - P.K y w i j) h _ hm' (hr y w) z
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub] at hu'
    exact sub_nonneg.mp hu'
  letI : InnerProductSpace.Core ℝ (space f) := core h h₁
  letI : NormedAddCommGroup (space f) := @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ _
  letI : InnerProductSpace ℝ (space f) := InnerProductSpace.ofCore (core h h₁)
  obtain ⟨d,_,_,_,hd,hmax,_⟩ := h.minimum_dimension h₁ hb
  refine ⟨d,hmax,space f,inferInstance,inferInstance,inferInstance,v f 1,
    fun x => Alice.A f (g x),B,hd.symm,?_,?_,?_,fun y => P.total y₀ hl y (B y) (he y),
    fun x y w => Alice.commute (g x) (B y w) (hcom y w),?_⟩
  · have hv : ‖v f 1‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change row h (v f 1) (v f 1) = 1
      rw [row_v]
      change f ((1:G)⁻¹*1) = 1
      simpa using h₁
    nlinarith [norm_nonneg (v f 1)]
  · exact fun x => ⟨Alice.selfAdjoint h (g x), Alice.bounds h (g x)⟩
  · exact fun y w => ⟨had y w, fun z =>
      ⟨effect_nonneg h _ (he y w) (hp y w) z, hu y w z⟩⟩
  · intro x y w
    have hj : ⟪v f 1,Alice.A f (g x) (B y w (v f 1))⟫ = minus x y w :=
      (Alice.joint h (g x) (B y w) (P.K y w) (had y w) (hcom y w) (he y w)).trans (hc x y w)
    have hw : ⟪v f 1,B y w (v f 1)⟫ = mass y w := by
      change row h (v f 1) (B y w (v f 1)) = _
      rw [symmetric h,row_v,he,hm]
    exact ⟨hj, by rw [inner_sub_right,hw,hj]⟩

end ProbeKernels
end Distinctions.Probe
