module

public import Distinctions.Forgetting.Transport

@[expose] public section

/-!
# Fluctuation identities on finite alphabets

The Laws of Forgetting, §5. The exponential mean is the mass the reverse
law puts on the forward support. It is one exactly under reverse support.
The tail inequality needs only forward support. Involution gives the exact
pairing of opposite scores. All probabilities refer to one complete film.
-/
noncomputable section
open Finset
namespace Distinctions.FiniteProbInfo.Law
variable {Ω : Type*} [Fintype Ω] (P Q : Law Ω)

/-- Log likelihood on forward support. Values off that support have zero weight. -/
def score (_ : P.Supported Q) (i : Ω) := Real.log (P.mass i / Q.mass i)

theorem mean_score (h : P.Supported Q) : P.mean (P.score Q h) = P.kl Q h := rfl

theorem mean_score_nonneg (h : P.Supported Q) : 0 ≤ P.mean (P.score Q h) :=
  P.kl_nonneg Q h

theorem exp_score (h : P.Supported Q) (i : Ω) (hp : 0 < P.mass i) :
    P.mass i = Real.exp (P.score Q h i) * Q.mass i := by
  rw [score,Real.exp_log (div_pos hp (h i hp)),div_mul_cancel₀ _ (h i hp).ne']

theorem exp_neg_mass (h : P.Supported Q) (i : Ω) :
    P.mass i * Real.exp (-P.score Q h i) = if 0 < P.mass i then Q.mass i else 0 := by
  rcases (P.nonneg i).eq_or_lt with hz|hp
  · simp [← hz]
  rw [if_pos hp,score,Real.exp_neg,Real.exp_log (div_pos hp (h i hp)),inv_div,
    mul_div_cancel₀ _ hp.ne']

theorem fluctuation_support (h : P.Supported Q) :
    P.mean (fun i => Real.exp (-P.score Q h i)) =
      ∑ i ∈ univ.filter (fun i => 0 < P.mass i), Q.mass i := by
  simp only [mean,sum_filter,exp_neg_mass]

theorem fluctuation_iff (h : P.Supported Q) :
    P.mean (fun i => Real.exp (-P.score Q h i)) = 1 ↔ Q.Supported P := by
  rw [P.fluctuation_support Q h,sum_filter]
  have le (i : Ω) (_ : i ∈ univ) :
      (if 0 < P.mass i then Q.mass i else 0) ≤ Q.mass i := by
    split
    · exact le_rfl
    exact Q.nonneg i
  constructor
  · intro he i hi
    have hh := (sum_eq_sum_iff_of_le le).mp (he.trans Q.total.symm) i (mem_univ i)
    by_contra hn
    rw [if_neg hn] at hh
    exact hi.ne hh
  intro hs
  refine (sum_congr rfl (g := Q.mass) fun i _ => ?_).trans Q.total
  split
  · exact rfl
  next hn => exact ((Q.nonneg i).eq_or_lt.resolve_right (mt (hs i) hn))

theorem negative_tail (h : P.Supported Q) (a : ℝ) :
    (∑ i ∈ univ.filter (fun i => P.score Q h i ≤ -a), P.mass i) ≤ Real.exp (-a) := by
  rw [sum_filter]
  calc
    _ ≤ ∑ i, Real.exp (-a) * Q.mass i := by
      refine sum_le_sum fun i _ => ?_
      have nn := mul_nonneg (Real.exp_pos (-a)).le (Q.nonneg i)
      split
      next hi =>
        rcases (P.nonneg i).eq_or_lt with hz|hp
        · exact hz ▸ nn
        exact (P.exp_score Q h i hp).le.trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hi) (Q.nonneg i))
      exact nn
    _ = _ := by rw [← mul_sum,Q.total,mul_one]

variable (J : Equiv.Perm Ω) (hj : Function.Involutive J)

include hj

theorem reversed_mass (i : Ω) : (P.transport J).mass i = P.mass (J i) := by
  change P.mass (J.symm i) = _
  rw [J.symm_apply_eq.mpr (hj i).symm]

theorem reverse_support (h : P.Supported (P.transport J)) :
    (P.transport J).Supported P := by
  intro i hi
  rw [P.reversed_mass J hj] at hi
  have he := h (J i) hi
  rwa [P.transport_apply] at he

theorem fluctuation (h : P.Supported (P.transport J)) :
    P.mean (fun i => Real.exp (-P.score (P.transport J) h i)) = 1 :=
  (P.fluctuation_iff _ h).mpr (P.reverse_support J hj h)

theorem score_antisymm (h : P.Supported (P.transport J)) (i : Ω) :
    P.score (P.transport J) h (J i) = -P.score (P.transport J) h i := by
  rw [score,score,transport_apply,P.reversed_mass J hj,← inv_div,Real.log_inv]

theorem detailed_fluctuation (h : P.Supported (P.transport J)) (a : ℝ) :
    (∑ i ∈ univ.filter (fun i => P.score (P.transport J) h i = a), P.mass i) =
      Real.exp a * ∑ i ∈ univ.filter (fun i => P.score (P.transport J) h i = -a), P.mass i := by
  rw [sum_filter,sum_filter,mul_sum]
  refine Fintype.sum_equiv J _ _ fun i => ?_
  simp only [P.score_antisymm J hj h,neg_inj]
  split
  next he =>
    rcases (P.nonneg i).eq_or_lt with hz|hp
    · have hn : P.mass (J i) = 0 := by
        rw [← P.reversed_mass J hj]
        exact ((P.transport J).nonneg i).eq_or_lt.resolve_right
          (mt (P.reverse_support J hj h i) (not_lt.mpr hz.ge)) |>.symm
      rw [hn,mul_zero,← hz]
    rw [← he,← P.reversed_mass J hj]
    exact P.exp_score _ h i hp
  rw [mul_zero]

end Distinctions.FiniteProbInfo.Law
