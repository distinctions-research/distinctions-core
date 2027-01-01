module

public import Distinctions.Memory.FinitePulseGeometry

@[expose] public section

/-!
# Exact finite-pulse CHSH bound, What a Memory Must Do §§32–33

Both scores use directly measured comparisons. The corrected score uses
4q(1−q). The old score uses 4q. The bound follows from the three-marker
quadratic form, without constructing the whole commuting representation.
-/

noncomputable section
namespace Distinctions.Memory.Carrier

open Distinctions.Probe

variable {E G Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Group G] [Fintype Ω] {v : E} (hv : ‖v‖ = 1) (O : E ≃ₗᵢ[ℝ] E)
  (hl : 0 < strength v O) (hu : strength v O < 1)
  (P : Carrier G (Tangent v) (Fin 2) Ω) (g : Fin 2 → G) (B : Fin 2 → Ω → ℝ)

def bobMean (y : Fin 2) := ∑ b, B y b * P.p y b

/-- Correlations from the exact finite-strength proxy for Alice minus. -/
def corrected (x y : Fin 2) :=
  ∑ b, B y b * (P.p y b - 2 *
    (P.distance hv O y b 1 (g x) / (4 * strength v O * (1 - strength v O))))

/-- The same computation with the weak-pulse normalization. -/
def old (x y : Fin 2) :=
  ∑ b, B y b * (P.p y b - 2 * (P.distance hv O y b 1 (g x) / (4 * strength v O)))

include hl hu

theorem corrected_eq (x y : Fin 2) :
    P.corrected hv O g B x y = ((P.remote hv O hl hu g).data y).corr (B y) x := by
  unfold corrected Remote.corr
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← P.remote_minus hv O hl hu, Remote.minus, P.remote_mass hv O hl hu]
  ring

theorem old_eq (x y : Fin 2) :
    P.old hv O g B x y =
      strength v O * P.bobMean B y + (1 - strength v O) * P.corrected hv O g B x y := by
  rw [old, bobMean, corrected, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := sub_pos.mpr hu
  field_simp
  ring

theorem old_score :
    bellScore (P.old hv O g B) =
      2 * strength v O * P.bobMean B 0 + (1 - strength v O) * bellScore (P.corrected hv O g B) := by
  simp only [bellScore, P.old_eq hv O hl hu]
  ring

theorem corrected_bell (hb : ∀ y, Signed (B y)) :
    |bellScore (P.corrected hv O g B)| ≤ 2 * Real.sqrt 2 := by
  let F := P.remote hv O hl hu g
  have hz : Signed (fun _ : Ω => (0 : ℝ)) := fun _ => by norm_num
  have h := (F.data 0).crossed_monogamy (F.data 1) (F.common 0 1) (hb 0) (hb 1) hz hz
  have hsq : (F.data 0).score (F.data 1) (B 0) (B 1) ^ 2 ≤ 8 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans h
  simp only [bellScore, P.corrected_eq hv O hl hu]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
  exact hsq

/-- The original proxy has a local bias term 2q times Bob's first mean. -/
theorem finite_bell (hb : ∀ y, Signed (B y)) :
    |bellScore (P.old hv O g B) - 2 * strength v O * P.bobMean B 0| ≤
      2 * Real.sqrt 2 * (1 - strength v O) := by
  rw [P.old_score hv O hl hu, add_sub_cancel_left, abs_mul, abs_of_pos (sub_pos.mpr hu),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (P.corrected_bell hv O hl hu g B hb) (sub_pos.mpr hu).le

end Distinctions.Memory.Carrier
