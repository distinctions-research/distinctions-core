module

public import Distinctions.Dimension.Bloch

@[expose] public section

/-!
# Directional tomography of a two-mode principal symbol

Common World to Gravity LXVI. Assume the resolved positive-branch weight
in every nonsilent direction is given by the Bloch projector. This module
proves the rank test and gives the active quotient. It does not derive the
weight law from a microscopic transfer or recover it from coarse readings.
-/
noncomputable section
namespace Distinctions.Front.Symbol
open Memory.Bloch FiniteMatrixQuantum Module
open scoped RealInnerProductSpace

variable {P : Type*} [AddCommGroup P] [Module ℝ P]
  (B : P →ₗ[ℝ] Space)

/-- Only directions with nonzero Bp have a defined two-way split. -/
def Separates : Prop :=
  ∀ A C : Qubit, Density A → Density C →
    (∀ p, B p ≠ 0 → mean A (rho (‖B p‖⁻¹ • B p)) = mean C (rho (‖B p‖⁻¹ • B p))) →
      A = C

/-- Missing even one independent direction leaves an antipodal pair of
distinct trace-one projections that produce exactly the same readings. -/
theorem missed_pair (h : ¬Function.Surjective B) :
    ∃ v : Space, ‖v‖ = 1 ∧ rho v ≠ rho (-v) ∧
      ∀ p, mean (rho v) (rho (‖B p‖⁻¹ • B p)) =
        mean (rho (-v)) (rho (‖B p‖⁻¹ • B p)) := by
  have ht : (LinearMap.range B)ᗮ ≠ ⊥ := by
    rw [Ne, Submodule.orthogonal_eq_bot_iff, LinearMap.range_eq_top]
    exact h
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  refine ⟨v,hv,?_,fun p => ?_⟩
  · intro he
    have ha := congrArg (fun x => ⟪v,x⟫) (injective he)
    simp only [inner_neg_right, real_inner_self_eq_norm_sq,hv] at ha
    norm_num at ha
  · have hz := (Submodule.mem_orthogonal _ _).mp hu (B p) ⟨p,rfl⟩
    simp only [probability, v, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, hz, mul_zero, neg_zero]

theorem separates_iff_surjective : Separates B ↔ Function.Surjective B := by
  constructor
  · intro hs
    by_contra hn
    obtain ⟨v,hv,he,hm⟩ := missed_pair B hn
    exact he (hs _ _ (positive _ hv.le) (positive _ (by rw [norm_neg,hv])) (fun p _ => hm p))
  · intro hs A C ha hc h
    let v := vector A - vector C
    suffices hv : v = 0 by
      rw [← rho_vector ha,← rho_vector hc, sub_eq_zero.mp hv]
    by_contra hv
    obtain ⟨p,hp⟩ := hs v
    have he := h p (hp.trans_ne hv)
    rw [← rho_vector ha, ← rho_vector hc, probability, probability, hp,
      real_inner_smul_left, real_inner_smul_left] at he
    have hi : ⟪v,vector A⟫ = ⟪v,vector C⟫ := by
      apply mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr hv))
      linarith
    have hz : ⟪v,v⟫ = 0 := by
      change ⟪v,vector A - vector C⟫ = 0
      rw [inner_sub_right, hi, sub_self]
    exact hv (inner_self_eq_zero.mp hz)

/-- The number of detectable covector directions is exactly three iff
the resolved sign measurements distinguish all qubit preparations. -/
theorem active_rank :
    Separates B ↔ finrank ℝ (P ⧸ LinearMap.ker B) = 3 := by
  rw [separates_iff_surjective, ← LinearMap.range_eq_top, B.quotKerEquivRange.finrank_eq]
  have hs : finrank ℝ Space = 3 := by simp [Space]
  refine ⟨fun he => ?_, fun he => Submodule.eq_top_of_finrank_eq (he.trans hs.symm)⟩
  rw [he,finrank_top]
  exact hs

/-- On removing silent directions, the map to the Euclidean symbol space
is a linear equivalence with no choice of representative required. -/
def activeEquiv (h : Separates B) : (P ⧸ LinearMap.ker B) ≃ₗ[ℝ] Space :=
  B.quotKerEquivOfSurjective ((separates_iff_surjective B).mp h)

end Distinctions.Front.Symbol
