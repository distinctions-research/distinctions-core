module

public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# Independent observers, affinity and decision advantage

*What a Memory Must Do*, §§27–28. A finite experiment carries two laws
for the same report alphabet. The alphabet may differ between contexts
and may depend on earlier answers in a feedback experiment.
-/

noncomputable section
namespace Distinctions.Memory.Banks
open Distinctions.FiniteProbInfo Finset

structure Experiment where
  Ω : Type
  finite : Fintype Ω
  blank : @Law Ω finite
  pulse : @Law Ω finite

attribute [instance] Experiment.finite

namespace Experiment
variable (E : Experiment)

def affinity := ∑ z, Real.sqrt (E.blank.mass z * E.pulse.mass z)

def variation := (∑ z, |E.blank.mass z - E.pulse.mass z|)/2

def loss := 1 - E.affinity

def guess := (1 + E.variation)/2

theorem affinity_nonneg : 0 ≤ E.affinity := sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem affinity_le_one : E.affinity ≤ 1 := by
  have h := Real.sum_sqrt_mul_sqrt_le univ E.blank.nonneg E.pulse.nonneg
  rw [E.blank.total,E.pulse.total,Real.sqrt_one,one_mul] at h
  simpa only [affinity,Real.sqrt_mul (E.blank.nonneg _)] using h

theorem loss_nonneg : 0 ≤ E.loss := sub_nonneg.mpr E.affinity_le_one

theorem loss_le_one : E.loss ≤ 1 := sub_le_self _ E.affinity_nonneg

theorem variation_nonneg : 0 ≤ E.variation :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

private theorem scalar {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p+q-2*Real.sqrt (p*q) ≤ |p-q| := by
  rcases le_total p q with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [Real.le_sqrt_of_sq_le (show p^2 ≤ p*q by nlinarith)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Real.le_sqrt_of_sq_le (show q^2 ≤ p*q by nlinarith)]

theorem loss_le_variation : E.loss ≤ E.variation := by
  have h := sum_le_sum (s := univ) (fun i _ => scalar (E.blank.nonneg i) (E.pulse.nonneg i))
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,E.blank.total,E.pulse.total] at h
  unfold loss affinity variation
  linarith

theorem variation_sq : E.variation^2 ≤ 1 - E.affinity^2 := by
  let p (i) := Real.sqrt (E.blank.mass i)
  let q (i) := Real.sqrt (E.pulse.mass i)
  have hp (i) : (p i)^2 = E.blank.mass i := Real.sq_sqrt (E.blank.nonneg _)
  have hq (i) : (q i)^2 = E.pulse.mass i := Real.sq_sqrt (E.pulse.nonneg _)
  have ha (i) : p i * q i = Real.sqrt (E.blank.mass i * E.pulse.mass i) :=
    (Real.sqrt_mul (E.blank.nonneg i) _).symm
  have hprod (i) : |p i-q i| *(p i+q i) = |E.blank.mass i-E.pulse.mass i| := by
    have hpos : 0 ≤ p i + q i := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    conv_lhs => rhs; rw [← abs_of_nonneg hpos]
    rw [← abs_mul,mul_comm,← sq_sub_sq,hp,hq]
  have hminus (i) : |p i-q i|^2 = E.blank.mass i+E.pulse.mass i -
      2*Real.sqrt (E.blank.mass i * E.pulse.mass i) := by
    rw [sq_abs,← ha]
    nlinarith only [hp i,hq i]
  have hplus (i) : (p i+q i)^2 = E.blank.mass i+E.pulse.mass i +
      2*Real.sqrt (E.blank.mass i * E.pulse.mass i) := by
    rw [← ha]
    nlinarith only [hp i,hq i]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => |p i-q i|) (fun i => p i+q i)
  simp only [hprod,hminus,hplus,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    E.blank.total,E.pulse.total] at h
  unfold variation affinity
  nlinarith only [h]

theorem variation_le_one : E.variation ≤ 1 :=
  by nlinarith [E.variation_sq,sq_nonneg E.affinity]

theorem bounds :
    1 - E.affinity ≤ E.variation ∧ E.variation ≤ Real.sqrt (1 - E.affinity^2) :=
  ⟨E.loss_le_variation,Real.le_sqrt_of_sq_le E.variation_sq⟩

/-- A true answer predicts the pulse. -/
def success (d : E.Ω → Bool) :=
  (∑ i, if d i then E.pulse.mass i else E.blank.mass i)/2

theorem optimal_guess : IsGreatest (Set.range E.success) E.guess := by
  have he : E.guess = (∑ i, max (E.blank.mass i) (E.pulse.mass i))/2 := by
    have h (i) : max (E.blank.mass i) (E.pulse.mass i) =
        (E.blank.mass i + E.pulse.mass i + |E.blank.mass i - E.pulse.mass i|)/2 := by
      rcases le_total (E.blank.mass i) (E.pulse.mass i) with hi|hi
      · rw [max_eq_right hi,abs_of_nonpos (sub_nonpos.mpr hi)]; ring
      · rw [max_eq_left hi,abs_of_nonneg (sub_nonneg.mpr hi)]; ring
    simp only [guess,variation,h,div_eq_mul_inv,← Finset.sum_mul,sum_add_distrib,E.blank.total,E.pulse.total]
    ring
  rw [he]
  constructor
  · refine ⟨fun i => decide (E.blank.mass i ≤ E.pulse.mass i),?_⟩
    unfold success
    congr 1
    exact sum_congr rfl fun i _ => by simp [max_def]
  · rintro _ ⟨d,rfl⟩
    unfold success
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by norm_num)
    split
    · exact le_max_right _ _
    · exact le_max_left _ _

end Experiment
end Distinctions.Memory.Banks
