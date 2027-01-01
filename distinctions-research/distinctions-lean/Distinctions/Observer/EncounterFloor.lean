module

public import Distinctions.Observer.EncounterMoment
public import Distinctions.Observer.EncounterLoss

@[expose] public section

/-!
# From branch estimates to the wrong-order test

These are conditional bounds. The sample records a common angle and
the high-branch vectors, scaled so that their squared norms sum to h.
Constructing a sample from a spectral lift is a separate problem.
-/

noncomputable section
namespace Distinctions.Observer.Encounter
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {κ ι : Type*} [Fintype κ] [Fintype ι]
variable {l : List (Submodule ℂ E)} {u z : ℂ} {v : κ → E}
  {w b q : ι → ℝ} {a h d : ℝ}

structure Sample (l : List (Submodule ℂ E)) (u : ℂ) (v : κ → E) (a h d : ℝ) : Prop where
  phase_norm : ‖u‖ = 1
  mass : ∑ j, ‖v j‖^2 = h
  trace_bound : ∑ j, ‖passes l (v j)‖^2 ≤ a
  slope : ∑ j, deficitSum u l (v j) ≤ d

theorem sampled (s : Sample l u v a h d) : h-a ≤ 4*d := by
  have eq := sum_le_sum (s := univ) (fun j _ => history s.phase_norm l (v j))
  rw [sum_sub_distrib,← Finset.mul_sum,s.mass] at eq
  linarith only [s.trace_bound,s.slope,eq]

theorem probability (r : Rounding w b q h d (2*(1-z.im)))
    (s : Sample l u v a h d) (hy : -(5/8) ≤ z.im) :
    1/16-2*Real.sqrt (error z z) ≤ a := by
  have hn := le_trans (sum_nonneg (fun j _ => sq_nonneg ‖passes l (v j)‖)) s.trace_bound
  have he : 2*error z z = 1+z.re^2-z.im^2 := by
    rw [error,Complex.mul_re]
    ring
  have hn' := Real.sqrt_nonneg (error z z)
  by_cases small : 1/1024 ≤ error z z
  · have t : 1/32 ≤ Real.sqrt (error z z) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ error z z by linarith)]
    linarith
  have y : 0 ≤ z.im := by
    by_contra! h
    nlinarith [sq_nonneg z.re]
  have upper : z.im ≤ 1 := by
    have := le_trans (sum_nonneg (fun i _ =>
      mul_nonneg (r.positive i) (sq_nonneg (q i)))) r.chord
    linarith
  have he' : 0 ≤ error z z := by nlinarith [sq_nonneg z.re]
  apply rounded_loss r hn (by positivity) _ (sampled s)
  rw [mul_pow,Real.sq_sqrt he']
  nlinarith [sq_nonneg z.re]

theorem floor_of_zero (r : Rounding w b q h d (2*(1-z.im)))
    (s : Sample l u v 0 h d) (hy : -(5/8) ≤ z.im) : 1/1024 ≤ error z z := by
  have h := probability r s hy
  have p : 0 < Real.sqrt (error z z) := by linarith
  nlinarith [Real.sq_sqrt (Real.sqrt_pos.mp p).le]

end Distinctions.Observer.Encounter
