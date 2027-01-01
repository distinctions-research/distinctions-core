module

public import Distinctions.Observer.EncounterPartnerBound

@[expose] public section

/-!
# Saturation of the successful output space

An isometric inclusion G specifies the successful output rows,
pulled back through the operation. Exact fresh success determines
the probability on every subsequent input.
-/

noncomputable section
namespace Distinctions.Observer.EncounterPartner
open scoped InnerProductSpace ComplexConjugate

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ X] [FiniteDimensional ℂ E]

variable {A : X →ₗᵢ[ℂ] E} {o : X} {b : E}

def detect (G : X →ₗᵢ[ℂ] E) : E →ₗ[ℂ] X := LinearMap.adjoint G.toLinearMap

theorem dual (G : X →ₗᵢ[ℂ] E) (x : X) (y : E) :
    ⟪x,detect G y⟫_ℂ = ⟪G x,y⟫_ℂ := LinearMap.adjoint_inner_right _ _ _

theorem residual (G : X →ₗᵢ[ℂ] E) (y : E) :
    ‖y-G (detect G y)‖^2 = ‖y‖^2 - ‖detect G y‖^2 := by
  have h : ⟪y,G (detect G y)⟫_ℂ = ⟪detect G y,detect G y⟫_ℂ :=
    (LinearMap.adjoint_inner_left G.toLinearMap _ _).symm
  rw [norm_sub_sq (𝕜 := ℂ),G.norm_map,h,inner_self_eq_norm_sq]
  ring

theorem contract (G : X →ₗᵢ[ℂ] E) (y : E) : ‖detect G y‖ ≤ ‖y‖ := by
  nlinarith [residual G y,sq_nonneg ‖y-G (detect G y)‖,norm_nonneg y]

theorem saturation (G : X →ₗᵢ[ℂ] E) (hf : ∀ x, ‖detect G (A x)‖ = ‖x‖) (y : E) :
    detect G y = detect G (A (detect A y)) := by
  have fix (x : X) : G (detect G (A x)) = A x := by
    have e := residual G (A x)
    rw [hf,A.norm_map,sub_self] at e
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))).symm
  apply ext_inner_left ℂ
  intro v
  have hi : ∀ x, 1 * ‖x‖^2 ≤ ‖detect G (A x)‖^2 := by simp [hf]
  obtain ⟨x,rfl⟩ := onto hi zero_lt_one v
  change ⟪detect G (A x),_⟫_ℂ = ⟪detect G (A x),_⟫_ℂ
  rw [dual,dual,fix,A.inner_map_map,dual]

theorem stationary (h : Promises A o b) (G : X →ₗᵢ[ℂ] E)
    (hf : ∀ x, ‖detect G (A x)‖ = ‖x‖) : ‖detect G b‖^2 = 1/9 := by
  have he : detect A b = (1/3:ℂ) • o := by
    apply ext_inner_left ℂ
    intro x
    rw [dual,h.gram,inner_smul_right]
    ring
  rw [saturation G hf b,hf,he,norm_smul,h.initial]
  norm_num [norm_div]

theorem job_bound {p₀ p₁ p₂ : ℝ} (hn : 0 ≤ p₀) (hs : p₀+p₁+p₂ = 1) :
    p₂+p₁/2 ≤ (1+p₂)/2 := by linarith

theorem stationary_job (h : Promises A o b) (G : X →ₗᵢ[ℂ] E)
    (hf : ∀ x, ‖detect G (A x)‖ = ‖x‖) {p₀ p₁ : ℝ} (hn : 0 ≤ p₀)
    (hs : p₀+p₁+‖detect G b‖^2 = 1) : ‖detect G b‖^2+p₁/2 ≤ 5/9 := by
  linarith [stationary h G hf,job_bound hn hs]

end Distinctions.Observer.EncounterPartner
