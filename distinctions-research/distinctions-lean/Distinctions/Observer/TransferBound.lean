module

public import Distinctions.Observer.TransferEnergy
public import Distinctions.Observer.TransferRank
public import Distinctions.Observer.TransferScalar
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Learning a bit while preserving prior quantum work

The carrier begins maximally entangled with an inaccessible reference.
The new bit is fair. We bound recovery of the earlier work by a decoder
on the carrier. A projective decision on the carrier tests how well
the bit can be read. These are alternative experiments.
-/

noncomputable section
namespace Distinctions.Observer.Transfer

open Matrix Finset

variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]

theorem account {T : Type} [Fintype T] (M : T → Box I) {P : Box I} (hp : Sharp P)
    (h : ∀ i, (M i).rank ≤ P.rank) :
    ∑ i, ‖(M i).trace‖^2 ≤ size P * ∑ i, energy (M i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hr : ((M i).rank : ℝ) ≤ size P := by
    rw [size,←rank_projector hp.twice]
    exact_mod_cast h i
  exact (rank_trace (M i)).trans (mul_le_mul_of_nonneg_right hr (energy_pos _))

/-- Split the traces along a sharp reading. Cycle the first part so
that conservation gives the size of the good sector. Keep the second
part in decoding order so that it costs the actual error weight. -/
theorem branch {A : J → Box I} {B : L → Box I} {P : Box I}
    (ha : Complete A) (hb : Complete B) (hp : Sharp P) :
    score A B ≤ (size P + Real.sqrt (size (1-P) * weight A (1-P)))^2 := by
  let C (u : J × L) := A u.1 * (B u.2 * P)
  let E (u : J × L) := B u.2 * ((1 - P) * A u.1)
  have hc := account C hp fun u =>
    (rank_mul_le_right _ _).trans (rank_mul_le_right _ _)
  have he := account E hp.other fun u =>
    (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)
  have hz : ∀ u, (B u.2 * A u.1).trace = (C u).trace + (E u).trace := by
    intro u
    rw [show C u = A u.1 * (B u.2 * P) from rfl,trace_mul_comm (A u.1) (B u.2 * P),
      show E u = B u.2 * ((1-P) * A u.1) from rfl,Matrix.mul_assoc,
      ← trace_add,← Matrix.mul_add,← Matrix.add_mul,add_sub_cancel,Matrix.one_mul]
  unfold C at hc
  unfold E at he
  rw [correct_sum ha hb hp,←sq] at hc
  rw [error_sum A hb hp.other] at he
  unfold score
  simp_rw [hz]
  apply triangle (fun u => (C u).trace) (fun u => (E u).trace)
    hp.size_nonneg (Real.sqrt_nonneg _) hc
  rwa [Real.sq_sqrt (mul_nonneg hp.other.size_nonneg (weight_pos A hp.other))]

/-- The lost fraction on the decision test for the two equiprobable inputs. -/
def miss (A D : J → Box I) (P : Box I) :=
  (weight A (1-P) + weight D P) / (2 * Fintype.card I : ℝ)

/-- Bell fidelity, using the trace formula for a maximally entangled
input and the same decoding channel on both inputs. -/
def bell (A D : J → Box I) (B : L → Box I) :=
  (score A B + score D B) / (2 * (Fintype.card I : ℝ)^2)

theorem normalize {x a b e m : ℝ} (h : x ≤ (a + Real.sqrt (b * e))^2) (hm : 0 < m) :
    x / m^2 ≤ (a/m + Real.sqrt ((b/m)*(e/m)))^2 := by
  rw [div_mul_div_comm, Real.sqrt_div' _ (by positivity),← sq,Real.sqrt_sq hm.le,
    ← add_div,div_pow]
  exact div_le_div_of_nonneg_right h (by positivity)


theorem size_split (P : Box I) :
    size P + size (1-P) = (Fintype.card I : ℝ) := by
  rw [size,size,← Complex.add_re,← trace_add,add_sub_cancel,trace_one,Complex.natCast_re]

theorem residual {A D : J → Box I} (h : output A + output D = 1 + 1)
    (ha : Complete A) (P : Box I) :
    size (1-P) - weight A (1-P) = size P - weight D P := by
  have hsum : weight A P + weight D P = size P + size P := by
    rw [weight,weight,← Complex.add_re,← trace_add,← Matrix.mul_add,h,Matrix.mul_add,
      Matrix.mul_one,trace_add,Complex.add_re]
    rfl
  have ht : weight A P + weight A (1-P) = (Fintype.card I : ℝ) := by
    rw [← total_weight ha,weight,weight,← Complex.add_re,← trace_add,← Matrix.add_mul,
      add_sub_cancel]
    rfl
  linarith [size_split P]

/-- The upper bound only needs the joint tracial output, so it also
applies to pairs of channels which need not come from one unitary. -/
theorem tradeoff [Nonempty I] {A D : J → Box I} {B : L → Box I} {P : Box I}
    (ha : Complete A) (hd : Complete D) (hb : Complete B) (hp : Sharp P)
    (h : output A + output D = 1 + 1) :
    bell A D B ≤ (1 + Real.sqrt (2 * miss A D P))^2 / 4 := by
  let m := (Fintype.card I : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have h₀ := normalize (branch ha hb hp) hm
  have h₁ := normalize (branch hd hb hp.other) hm
  rw [sub_sub_cancel] at h₁
  have hu : size P/m + size (1-P)/m = 1 := by
    rw [←add_div,size_split]
    exact div_self hm.ne'
  have hv : size (1-P)/m - weight A (1-P)/m = size P/m - weight D P/m := by
    rw [←sub_div,←sub_div,residual h ha]
  have he := scalar (div_nonneg hp.size_nonneg hm.le)
    (div_nonneg hp.other.size_nonneg hm.le)
    (div_nonneg (weight_pos A hp.other) hm.le)
    (div_nonneg (weight_pos D hp) hm.le) hu hv h₀ h₁
  have hh : 2 * miss A D P = weight A (1-P)/m + weight D P/m := by
    change 2 * ((weight A (1-P) + weight D P)/(2*m)) = _
    ring
  rw [hh]
  convert he using 1
  unfold bell m
  ring

end Distinctions.Observer.Transfer
