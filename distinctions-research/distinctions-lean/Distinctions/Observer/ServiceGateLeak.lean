module

public import Distinctions.Observer.ServiceGateTrigger

@[expose] public section

/-!
# Accidental activation from a tracial marginal

Expand a purification in any basis of the spectator registers. A
tracial marginal assigns every unit ray of the tested system the same
probability. Summing over an orthonormal basis of a subspace gives the
exact rank fraction. Restrictions on other registers can only lower it.
-/

noncomputable section
namespace Distinctions.Observer.ServiceGate.Leak

open Submodule Finset Module
open scoped InnerProductSpace

abbrev Joint (ι H : Type*) := PiLp 2 (fun _ : ι => H)

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Only the tested system H has a prescribed marginal. -/
def Tracial (ψ : Joint ι H) : Prop :=
  ∀ u : H, ‖u‖ = 1 → ∑ i, ‖⟪u, ψ i⟫_ℂ‖^2 = (finrank ℂ H : ℝ)⁻¹

/-- Test P on H with the identity on all spectators. -/
def cylinder (ι : Type*) [Fintype ι] (P : Submodule ℂ H) : Submodule ℂ (Joint ι H) where
  carrier := {ψ | ∀ i, ψ i ∈ P}
  zero_mem' _ := P.zero_mem
  add_mem' h k i := P.add_mem (h i) (k i)
  smul_mem' a _ h i := P.smul_mem a (h i)

variable {ψ : Joint ι H} (P : Submodule ℂ H)

theorem project (ψ : Joint ι H) :
    ((cylinder ι P).orthogonalProjection ψ : Joint ι H) =
      (WithLp.equiv 2 (ι → H)).symm (fun i => (P.orthogonalProjection (ψ i) : H)) := by
  apply eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · exact fun i => (P.orthogonalProjection (ψ i)).property
  intro w hw
  rw [PiLp.inner_apply]
  exact sum_eq_zero fun i _ => orthogonalProjection_inner_eq_zero (ψ i) (w i) (hw i)

theorem rank_fraction (h : Tracial ψ) :
    ‖(cylinder ι P).orthogonalProjection ψ‖^2 = (finrank ℂ P : ℝ) / finrank ℂ H := by
  let b := stdOrthonormalBasis ℂ P
  change ‖((cylinder ι P).orthogonalProjection ψ : Joint ι H)‖ ^ 2 = _
  rw [project,PiLp.norm_sq_eq_of_L2]
  change ∑ i, ‖P.orthogonalProjection (ψ i)‖^2 = _
  simp_rw [← b.sum_sq_norm_inner, inner_orthogonalProjection_eq_of_mem_left]
  rw [sum_comm]
  have ha (j) := h (b j) (show ‖b j‖ = 1 from b.orthonormal.1 j)
  simp only [ha,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]

theorem smaller {D : Submodule ℂ (Joint ι H)} (hd : D ≤ cylinder ι P) (h : Tracial ψ) :
    ‖D.orthogonalProjection ψ‖ ≤ Real.sqrt ((finrank ℂ P : ℝ) / finrank ℂ H) := by
  let Q := cylinder ι P
  have hz : D.orthogonalProjection (ψ - Q.orthogonalProjection ψ) = 0 := by
    rw [orthogonalProjection_eq_zero_iff]
    exact (orthogonal_le hd) (sub_orthogonalProjection_mem_orthogonal ψ)
  rw [map_sub,sub_eq_zero] at hz
  rw [← rank_fraction P h,Real.sqrt_sq (norm_nonneg _),hz]
  have ht := D.orthogonalProjection.le_opNorm (Q.orthogonalProjection ψ)
  exact ht.trans ((mul_le_mul_of_nonneg_right D.orthogonalProjection_norm_le
    (norm_nonneg _)).trans_eq (one_mul _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem restricted (D : Submodule ℂ E) (e : E →ₗᵢ[ℂ] Joint ι H) (x : E)
    (hd : ∀ y ∈ D, ∀ i, e y i ∈ P) (h : Tracial (e x)) :
    ‖D.orthogonalProjection x‖ ≤ Real.sqrt ((finrank ℂ P : ℝ) / finrank ℂ H) := by
  have hm : D.map e.toLinearMap ≤ cylinder ι P := by
    rintro _ ⟨y,hy,rfl⟩
    exact hd y hy
  change ‖(D.orthogonalProjection x : E)‖ ≤ _
  rw [← e.norm_map,e.map_orthogonalProjection]
  exact smaller P hm h


theorem cumulative (D : Submodule ℂ E) (e : E →ₗᵢ[ℂ] Joint ι H)
    (hd : ∀ y ∈ D, ∀ i, e y i ∈ P) (x : ℕ → E) (n : ℕ)
    (h : ∀ j < n, Tracial (e (x j))) :
    ∑ j ∈ range n, ‖D.orthogonalProjection (x j)‖ ≤
      n * Real.sqrt ((finrank ℂ P : ℝ) / finrank ℂ H) := by
  refine (sum_le_sum fun j hj => restricted P D e (x j) hd (h j (mem_range.mp hj))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

variable {Θ : E ≃ₗᵢ⋆[ℂ] E} {F : E ≃ₗᵢ[ℂ] E} {S O A D : Submodule ℂ E}
    {V : S →ₗᵢ[ℂ] E}

/-- For a tagged gate it suffices to test the reversed nominal
trajectory. No tracial hypothesis on the actual trajectory is needed. -/
theorem activation (e : E →ₗᵢ[ℂ] Joint ι H) (hd : ∀ y ∈ D, ∀ i, e y i ∈ P)
    (ht : Tags Θ F S V O A D) (hr : ∀ y ∈ D, Θ (F y) ∈ Dᗮ) :
    ∃ U : E ≃ₗᵢ[ℂ] E, (∀ a : S, U a = V a) ∧ (∀ x, Θ (U (Θ x)) = U.symm x) ∧
      (∀ x ∈ untouched Θ F O D, U x = F x) ∧
      ∀ (R : ℕ → E ≃ₗᵢ[ℂ] E) (x : E) (n : ℕ),
        (∀ i < n, path F R x i ∈ O ∧ path F R x i ∈ Dᗮ) →
        (∀ i < n, Tracial (e (Θ (F (path F R x i))))) →
        ∀ a : S, ‖U (path U R x n) - V a‖ ≤
          2 * (n * Real.sqrt ((finrank ℂ P : ℝ) / finrank ℂ H)) +
            ‖path F R x n - a‖ := by
  obtain ⟨U,hv,hu,hw,h⟩ := tagged ht hr
  refine ⟨U,hv,hu,hw,?_⟩
  intro R x n hn hm a
  apply (h R x n hn a).trans
  exact add_le_add (mul_le_mul_of_nonneg_left
    (cumulative P D e hd (fun i => Θ (F (path F R x i))) n hm) (by norm_num)) le_rfl

end Distinctions.Observer.ServiceGate.Leak
