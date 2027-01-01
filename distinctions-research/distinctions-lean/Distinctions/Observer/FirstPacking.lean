module

public import Distinctions.Observer.FirstPackingRows
public import Distinctions.Observer.TransferRank

@[expose] public section

/-!
# How many coherent programs can fit at one date?

Compare the trace of the Gram matrix to its squared entry sum. The
ambient dimension bounds its rank. Ordering the histories by phase
bounds the squared sum in each row, including both ends of the arc.
-/

noncomputable section
namespace Distinctions.Observer.FirstPacking

open Matrix Finset
open scoped Matrix

variable {I : Type} [Fintype I] {m N : ℕ}

/-- The dimension estimate uses the actual number of selected histories
and any uniform constant in the ordered overlap bound. -/
theorem dimension (p : Fin m → I → ℂ) (hp : ∀ i, star (p i) ⬝ᵥ p i = (1:ℂ))
    {C : ℝ} (h : ∀ i j : Fin m, i ≠ j → ‖star (p i) ⬝ᵥ p j‖ *
      ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ) ≤ C) :
    (m:ℝ) ≤ Fintype.card I * (1 + 4*C^2) := by
  classical
  let P : Matrix I (Fin m) ℂ := Matrix.of fun i j => p j i
  let H := Pᴴ * P
  have hh (i j : Fin m) : H i j = star (p i) ⬝ᵥ p j := by
    simp only [H,P,mul_apply,conjTranspose_apply,of_apply,dotProduct,Pi.star_apply]
  have tr : H.trace = (m:ℂ) := by simp [trace,hh,hp]
  have rk : H.rank ≤ Fintype.card I :=
    (Matrix.rank_mul_le_right _ _).trans P.rank_le_card_height
  have ht := Transfer.rank_trace H
  rw [tr,Complex.norm_natCast,← PartnerChange.mass_trace,Complex.ofReal_re] at ht
  have hs : PartnerChange.mass H ≤ m * (1 + 4*C^2) := by
    have hu (i : Fin m) : ∑ j, ‖H i j‖^2 ≤ 1 + 4*C^2 := by
      simp only [hh]
      exact row i (fun j => ‖star (p i) ⬝ᵥ p j‖) (fun _ => norm_nonneg _)
        (by simp [hp]) (h i)
    simpa only [PartnerChange.mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => hu i)
  by_cases hm : m = 0
  · rw [hm,Nat.cast_zero]
    positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have h' := ht.trans (mul_le_mul (Nat.cast_le.mpr rk) hs
    (by unfold PartnerChange.mass; positivity) (by positivity))
  apply le_of_mul_le_mul_left _ hm'
  linarith only [h']

/-- At least one history per five consecutive indices remains on the
selected arc. The error scale d controls the overlaps within it. -/
theorem bound {d : ℝ} (p : Fin m → I → ℂ) (hp : ∀ i, star (p i) ⬝ᵥ p i = (1:ℂ))
    (hm : N / 5 ≤ m)
    (h : ∀ i j : Fin m, i ≠ j → ‖star (p i) ⬝ᵥ p j‖ *
      ((i.val - j.val + (j.val - i.val) : ℕ) : ℝ) ≤ 840 * N * d) :
    ((N / 5 : ℕ) : ℝ) / (1 + 4 * (840 * (N : ℝ) * d)^2) ≤ Fintype.card I := by
  exact (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr hm).trans (dimension p hp h))

end Distinctions.Observer.FirstPacking
