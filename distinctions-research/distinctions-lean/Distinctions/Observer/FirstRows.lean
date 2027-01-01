module

public import Distinctions.Observer.FirstPacking
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Using two histories in one decision

Use a moving basis on each copy of the common slice plane. Its first
vector is the dominant direction for that history. On the output spin
use the reset direction of the first history as the first coordinate.
The two row tests are against the same damaged-word decision.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open Matrix

abbrev Mat := Matrix Bool Bool ℂ

def Small (X : Mat) : Prop := ∀ i j, ‖X i j‖ ≤ 1

def area (X : Mat) := X false false * X true true - X false true * X true false

/-- Two anchors in a common frame certify an area bound. -/
theorem anchors (R U : Mat) (h : ‖area (R * U)‖ ≥ 1/3) (hu : ‖area U‖ ≤ 1) :
    1/3 ≤ ‖area R‖ := by
  have ha : area (R * U) = area R * area U := by
    simp only [area,mul_apply,Fintype.sum_bool]
    ring
  rw [ha,norm_mul] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hu)

theorem pivot {L : Mat} {d : ℝ} (hd : d ≤ 1/1000) (hl : Small L)
    (ha : 1/3 ≤ ‖area L‖) (h0 : ‖L false false‖ ≤ 4*d) :
    1/4 ≤ ‖L false true‖ := by
  have h := ha.trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul] at h
  linarith [mul_le_of_le_one_right (norm_nonneg (L false false)) (hl true true),
    mul_le_of_le_one_right (norm_nonneg (L false true)) (hl true false)]

/-- Invert a two-component row by the adjugate. -/
theorem undo {X R : Mat} {d : ℝ} (hr : Small R) (ha : 1/3 ≤ ‖area R‖)
    (ht : ∀ j, ‖(X * Rᴴ) false j‖ ≤ d) (j : Bool) :
    ‖X false j‖ ≤ 6*d := by
  have h : X false j * star (area R) =
      (X * Rᴴ) false j * star (R (!j) (!j)) -
      (X * Rᴴ) false (!j) * star (R j (!j)) := by
    cases j <;> simp only [area,mul_apply,conjTranspose_apply,Fintype.sum_bool,
      Bool.not_false,Bool.not_true,star_sub,StarMul.star_mul] <;> ring
  have q := (congrArg norm h).le.trans (norm_sub_le _ _)
  simp only [norm_mul,norm_star] at q
  have t := mul_le_mul_of_nonneg_left ha (norm_nonneg (X false j))
  linarith [ht j,ht (!j),
    mul_le_of_le_one_right (norm_nonneg ((X * Rᴴ) false j)) (hr (!j) (!j)),
    mul_le_of_le_one_right (norm_nonneg ((X * Rᴴ) false (!j))) (hr j (!j))]

/-- L and R are the site restrictions of the one and zero isometries
respectively. G uses the first history on the left and the second on
the right. The reverse experiment must keep those logical roles. -/
structure Test (L G R : Mat) (d : ℝ) : Prop where
  left : Small L
  right : Small R
  block : Small G
  leftArea : 1/3 ≤ ‖area L‖
  rightArea : 1/3 ≤ ‖area R‖
  aligned : ‖L false false‖ ≤ 4*d
  crossed : ∀ j, ‖(L * G * Rᴴ) false j‖ ≤ d

theorem Test.discard {L G R : Mat} {d : ℝ} (h : Test L G R d)
    (hd : d ≤ 1/1000) (j : Bool) : ‖G true j‖ ≤ 40*d := by
  have hu := undo h.right h.rightArea h.crossed j
  have he : L false true * G true j =
      (L*G) false j - L false false * G false j := by
    simp only [mul_apply,Fintype.sum_bool]
    ring
  have q := (congrArg norm he).le.trans (norm_sub_le _ _)
  rw [norm_mul,norm_mul] at q
  have hp := mul_le_mul_of_nonneg_right (pivot hd h.left h.leftArea h.aligned)
    (norm_nonneg (G true j))
  linarith [h.aligned,mul_le_of_le_one_right (norm_nonneg (L false false)) (h.block false j)]

end Distinctions.Observer.FirstRows
