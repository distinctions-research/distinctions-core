module

public import Distinctions.Memory.FinitePulseRotation

@[expose] public section

/-!
# Fixed-strength monogamy and guessing from the original proxies

This combines the two crossed contexts of One Local Probe §§23–24 with
the calibration correction of What a Memory Must Do §32. For Charlie
the context order is reversed. His first marginal therefore comes from
the second context.
-/

noncomputable section
namespace Distinctions.Memory.Carrier

open Distinctions.Probe

variable {E G Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Group G] [Fintype Ω] {v : E} (hv : ‖v‖ = 1) (O : E ≃ₗᵢ[ℝ] E)
  (hl : 0 < strength v O) (hu : strength v O < 1)
  (P : Carrier G (Tangent v) (Fin 2) Ω) (g : Fin 2 → G) (B C : Fin 2 → Ω → ℝ)

/-- The shifted score before division by 1−q. -/
def centeredScore :=
  bellScore (P.old hv O g B) - 2 * strength v O * P.bobMean B 0

/-- Charlie's setting zero is jointly answered with Bob's setting one. -/
def reverseScore :=
  P.old hv O g C 0 1 + P.old hv O g C 1 1 +
    (P.old hv O g C 0 0 - P.old hv O g C 1 0) - 2 * strength v O * P.bobMean C 1

include hl hu

theorem centered_score_eq :
    P.centeredScore hv O g B = (1 - strength v O) *
      (((P.remote hv O hl hu g).data 0).score ((P.remote hv O hl hu g).data 1) (B 0) (B 1)) := by
  rw [centeredScore, P.old_score hv O hl hu, add_sub_cancel_left]
  simp only [bellScore, P.corrected_eq hv O hl hu, Remote.score]

theorem reverse_score_eq :
    P.reverseScore hv O g C = (1 - strength v O) *
      (((P.remote hv O hl hu g).data 1).score ((P.remote hv O hl hu g).data 0) (C 1) (C 0)) := by
  simp only [reverseScore, P.old_eq hv O hl hu, P.corrected_eq hv O hl hu, Remote.score]
  ring

/-- Both proxies are computed before correcting the pulse denominator. -/
theorem finite_monogamy (hb : ∀ y, Signed (B y)) (hc : ∀ y, Signed (C y)) :
    P.centeredScore hv O g B ^ 2 + P.reverseScore hv O g C ^ 2 ≤
      8 * (1 - strength v O) ^ 2 := by
  let F := P.remote hv O hl hu g
  have hm := (F.data 0).crossed_monogamy (F.data 1) (F.common 0 1)
    (hb 0) (hb 1) (hc 1) (hc 0)
  rw [P.centered_score_eq hv O hl hu, P.reverse_score_eq hv O hl hu, mul_pow, mul_pow,
    ← mul_add, mul_comm]
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

variable {Δ : Type} [Fintype Δ] [DecidableEq Δ] (hb : ∀ y, Signed (B y))
  (label : Ω → Δ) (stable : (P.remote hv O hl hu g).SamePair label 0 1)

/-- Same-record requirement is equality of Alice–record joint marginals
at both Bob settings. -/
def recordAt (hl : 0 < strength v O) (hu : strength v O < 1)
    (hb : ∀ y, Signed (B y)) (label : Ω → Δ)
    (stable : (P.remote hv O hl hu g).SamePair label 0 1) :=
  (P.remote hv O hl hu g).record B hb label stable

theorem score_record :
    (P.recordAt hv O g B hl hu hb label stable).score =
      P.centeredScore hv O g B / (1 - strength v O) := by
  rw [P.centered_score_eq hv O hl hu, mul_div_cancel_left₀ _ (sub_pos.mpr hu).ne']
  rfl

theorem finite_guess (x : Fin 2) :
    (P.recordAt hv O g B hl hu hb label stable).guessProb x ≤
      min 1 ((1 + Real.sqrt (2 - (P.centeredScore hv O g B / (1 - strength v O)) ^ 2 / 4)) / 2) := by
  have h := (P.recordAt hv O g B hl hu hb label stable).guess_bound x
  rwa [P.score_record hv O hl hu g B hb label stable] at h

theorem finite_guess_28 (x : Fin 2)
    (h : 14 / 5 * (1 - strength v O) ≤ |P.centeredScore hv O g B|) :
    (P.recordAt hv O g B hl hu hb label stable).guessProb x ≤ 3 / 5 := by
  apply Record.score_28
  rw [P.score_record hv O hl hu g B hb label stable, abs_div,
    abs_of_pos (sub_pos.mpr hu), le_div_iff₀ (sub_pos.mpr hu)]
  exact h

end Distinctions.Memory.Carrier
