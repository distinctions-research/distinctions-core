module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One operation, two incoming promises

A embeds all fresh triplet pairs. The additional unit vector b
is the distributed triplet pair. Its projection to the fresh space
is A o / 3. The successful output has precisely the dimension of
the fresh space. Its amplitudes under a common operation define
a single contraction F. The upper bound allows every such F.
-/

noncomputable section
namespace Distinctions.Observer.EncounterPartner
open scoped InnerProductSpace

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Promises (A : X →ₗᵢ[ℂ] E) (o : X) (b : E) : Prop where
  initial : ‖o‖ = 1
  returned : ‖b‖ = 1
  gram : ∀ x, ⟪A x,b⟫_ℂ = ⟪x,o⟫_ℂ / 3

def Guarantees (A : X →ₗᵢ[ℂ] E) (b : E) (F : E →ₗ[ℂ] X) (p : ℝ) :=
  (∀ x, p * ‖x‖^2 ≤ ‖F (A x)‖^2) ∧ p ≤ ‖F b‖^2

variable {A : X →ₗᵢ[ℂ] E} {o : X} {b : E} {F : E →ₗ[ℂ] X} {p : ℝ}

theorem together (h : Promises A o b) (x : X) :
    ‖A x+b‖^2 ≤ 4/3 * (‖x‖^2+1) := by
  have he : (⟪x,o⟫_ℂ).re ≤ ‖x‖ := by
    have hh := norm_inner_le_norm (𝕜 := ℂ) x o
    rw [h.initial,mul_one] at hh
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hh)
  rw [norm_add_sq (𝕜 := ℂ),h.gram,A.norm_map,h.returned]
  have e : RCLike.re (⟪x,o⟫_ℂ / 3) = (⟪x,o⟫_ℂ).re / 3 := by
    change (⟪x,o⟫_ℂ / 3).re = _
    norm_num [div_eq_mul_inv,Complex.mul_re,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  rw [e]
  nlinarith [sq_nonneg (‖x‖-1)]

theorem onto [FiniteDimensional ℂ X] (hf : ∀ x, p * ‖x‖^2 ≤ ‖F (A x)‖^2)
    (hp : 0 < p) : Function.Surjective (F.comp A.toLinearMap) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  change F (A x) = 0 at hx
  have hh := hf x
  rw [hx,norm_zero] at hh
  by_contra hn
  exact (not_lt_of_ge hh) (by simpa using mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hn)))

theorem upper [FiniteDimensional ℂ X] (h : Promises A o b)
    (hc : ∀ y, ‖F y‖ ≤ ‖y‖) (hg : Guarantees A b F p) : p ≤ 2/3 := by
  by_contra! hp
  obtain ⟨x,hx⟩ := onto hg.1 (by linarith) (F b)
  change F (A x) = F b at hx
  have he := (pow_le_pow_left₀ (norm_nonneg _) (hc (A x+b)) 2).trans (together h x)
  rw [map_add,hx,← two_smul ℝ (F b),norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
  have ha := hg.1 x
  rw [hx] at ha
  nlinarith [hg.2,mul_pos (show 0 < p-2/3 by linarith)
    (show 0 < ‖x‖^2+1 by nlinarith [sq_nonneg ‖x‖])]

end Distinctions.Observer.EncounterPartner
