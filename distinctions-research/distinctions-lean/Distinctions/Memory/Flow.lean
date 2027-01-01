module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Repeated channels produce a reversible one-parameter motion

What a Memory Must Do §10. The exponential is locally invertible at zero
in the real Banach algebra of channels. Its local inverse has derivative
one, so rescaling the local logarithm of a channel path gives its tangent.
This proves the product formula without requiring commuting channels at
different times, a Lie group theorem, or an inverse of any physical step.
-/

noncomputable section
namespace Distinctions.Memory.Flow
open NormedSpace Filter Topology Module

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem log_chart :
    ∃ g : A → A, g 1 = 0 ∧ HasFDerivAt g (1 : A →L[ℝ] A) 1 ∧
      ∀ᶠ y in 𝓝 (1:A), exp ℝ (g y) = y := by
  let I := ContinuousLinearEquiv.refl ℝ A
  have h : HasStrictFDerivAt (exp ℝ) (I : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  refine ⟨h.localInverse (exp ℝ) I 0,?_,?_,?_⟩
  · simpa only [exp_zero] using h.localInverse_apply_image
  · have hd := h.to_localInverse.hasFDerivAt
    rw [exp_zero] at hd
    exact hd
  · simpa only [exp_zero] using h.eventually_right_inverse

theorem unit_powers {L : ℝ → A} {a : A} (h₀ : L 0 = 1) (h : HasDerivAt L a 0) :
    Tendsto (fun n : ℕ => L (n:ℝ)⁻¹ ^ n) atTop (𝓝 (exp ℝ a)) := by
  obtain ⟨g,hg,hg',hi⟩ := log_chart (A:=A)
  have hgL : HasDerivAt (g ∘ L) a 0 := by
    have h' : HasFDerivAt g (1 : A →L[ℝ] A) (L 0) := h₀.symm ▸ hg'
    exact h'.comp_hasDerivAt _ h
  have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => n • g (L (n:ℝ)⁻¹)) atTop (𝓝 a) := by
    have ht := hgL.tendsto_slope_zero_right.comp hn
    simpa only [Function.comp_def,zero_add,h₀,hg,sub_zero,inv_inv,Nat.cast_smul_eq_nsmul] using ht
  have hl : Tendsto (fun n : ℕ => L (n:ℝ)⁻¹) atTop (𝓝 1) :=
    h₀ ▸ h.continuousAt.tendsto.comp (hn.mono_right nhdsWithin_le_nhds)
  apply ((exp_continuous (𝕂:=ℝ)).continuousAt.tendsto.comp hlim).congr'
  filter_upwards [hl.eventually hi] with n hn'
  rw [Function.comp_apply,exp_nsmul,hn']

theorem powers {L : ℝ → A} {a : A} (h₀ : L 0 = 1) (h : HasDerivAt L a 0) (t : ℝ) :
    Tendsto (fun n : ℕ => L (t / n) ^ n) atTop (𝓝 (exp ℝ (t • a))) := by
  have ht : HasDerivAt (fun s : ℝ => t*s) t 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul t
  have ha : HasDerivAt L a (t*0) := by simpa
  have ht' : HasDerivAt (fun s => L (t*s)) (t • a) 0 := ha.scomp _ ht
  simpa only [div_eq_mul_inv] using unit_powers (by simpa) ht'

theorem exp_mem (S : Set A) (hc : IsClosed S) (h₁ : (1:A) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {L : ℝ → A} {a : A} (h₀ : L 0 = 1) (hs : ∀ t, L t ∈ S) (h : HasDerivAt L a 0)
    (t : ℝ) : exp ℝ (t • a) ∈ S := by
  have hp (u : ℝ) (n : ℕ) : L u ^ n ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact hm _ ih _ (hs u)
  exact hc.mem_of_tendsto (powers h₀ h t) (Eventually.of_forall fun n => hp _ _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pointwise differentiability suffices in the finite preparation span. -/
theorem operator_diff (L : ℝ → V →ₗ[ℝ] V)
    (h : ∀ z, DifferentiableAt ℝ (fun t => L t z) 0) :
    DifferentiableAt ℝ (fun t => LinearMap.toContinuousLinearMap (L t)) 0 := by
  let b := finBasis ℝ V
  let e : (Fin (finrank ℝ V) → V) →ₗ[ℝ] V →L[ℝ] V :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ (b.constr ℝ).toLinearMap
  let p (t : ℝ) (i : Fin (finrank ℝ V)) := L t (b i)
  have hp : DifferentiableAt ℝ p 0 := differentiableAt_pi.mpr fun i => h _
  have he : (fun t => LinearMap.toContinuousLinearMap (L t)) =
      (LinearMap.toContinuousLinearMap e) ∘ p := by
    funext t
    change _ = LinearMap.toContinuousLinearMap (b.constr ℝ (fun i => L t (b i)))
    rw [b.constr_self]
  rw [he]
  exact (LinearMap.toContinuousLinearMap e).differentiableAt.comp _ hp

/-- Every velocity at the identity is realized along a path of invertible
elements of the same closed channel monoid. Both signs are available. -/
theorem exists_motion (S : Set (V →L[ℝ] V)) (hc : IsClosed S)
    (h₁ : (1 : V →L[ℝ] V) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (L : ℝ → V →ₗ[ℝ] V) (x w : V)
    (hs : ∀ t, LinearMap.toContinuousLinearMap (L t) ∈ S)
    (h₀ : L 0 = LinearMap.id) (hf : ∀ z, DifferentiableAt ℝ (fun t => L t z) 0)
    (hx : HasDerivAt (fun t => L t x) w 0) :
    ∃ c : ℝ → V →L[ℝ] V, c 0 = 1 ∧ (∀ t, c t ∈ S ∧ c t * c (-t) = 1) ∧
      Continuous c ∧ HasDerivAt (fun t => c t x) w 0 := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let B := fun t => LinearMap.toContinuousLinearMap (L t)
  let a := deriv B 0
  have hd : HasDerivAt B a 0 := (operator_diff L hf).hasDerivAt
  have he : B 0 = 1 := by unfold B; rw [h₀]; rfl
  have ha : a x = w := by
    have hx' : HasDerivAt (fun t => B t x) (a x) 0 := by
      simpa only [map_zero,add_zero] using hd.clm_apply (hasDerivAt_const (0:ℝ) x)
    exact hx'.unique hx
  refine ⟨fun t => exp ℝ (t • a), by simp, fun t => ⟨exp_mem S hc h₁ hm he hs hd t,?_⟩,?_,?_⟩
  · dsimp only
    rw [neg_smul,← exp_add_of_commute (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  · exact exp_continuous.comp (continuous_id.smul continuous_const)
  · rw [← ha]
    have ht : HasDerivAt (fun t : ℝ => exp ℝ (t • a)) a 0 := by
      simpa using hasDerivAt_exp_smul_const a (0:ℝ)
    simpa only [map_zero,add_zero] using ht.clm_apply (hasDerivAt_const (0:ℝ) x)

end Distinctions.Memory.Flow
