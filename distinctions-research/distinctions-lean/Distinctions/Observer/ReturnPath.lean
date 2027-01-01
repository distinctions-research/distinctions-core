module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Two readings of one history

At a cut each reader can predict one bit. Change the next unknown letter.
This toggles the answer while leaving that reader's current prediction,
previous scores and launch weight alone. The two readers may use different
pairings of the histories, and even different launch weights.

The normalized transfer matrix is needed only through its two row sums.
On a successful history the factors from the two directions cancel in
pairs. This gives a finite proof with no logarithms, valid at zero weight.
-/

noncomputable section
namespace Distinctions.Observer.ReturnPath
open Finset

variable {Ω I : Type*}

/-- Paired histories at a cut have the same weight. Their current scores
add to a constant. Earlier scores cannot distinguish the pair. -/
structure Paired [LinearOrder I] (μ : Ω → ℝ) (f : I → Ω → ℝ) (r : ℝ) where
  flip : I → Ω ≃ Ω
  same : ∀ i x, μ (flip i x) = μ x
  past : ∀ i j, j < i → ∀ x, f j (flip i x) = f j x
  total : ∀ i x, f i x + f i (flip i x) = 2 * r

variable [Fintype Ω]

/-- Integrate a product one fresh letter at a time. The factors need not
be independent, or even nonnegative. -/
theorem paired_sum [LinearOrder I] {μ : Ω → ℝ} {f : I → Ω → ℝ} {r : ℝ}
    (p : Paired μ f r) (s : Finset I) :
    ∑ x, μ x * ∏ i ∈ s, f i x = r ^ s.card * ∑ x, μ x := by
  induction s using Finset.induction_on_max with
  | h0 => simp
  | @step a s lt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (lt a h)
    let g := fun x => μ x * ∏ i ∈ s, f i x
    let t := fun x => g x * f a x
    have eq (x) : g (p.flip a x) = g x := by
      unfold g
      rw [p.same]
      exact congrArg _ (prod_congr rfl fun j hj => p.past a j (lt j hj) x)
    have add (x) : t x + t (p.flip a x) = (2*r) * g x := by
      unfold t
      rw [eq, ← mul_add, p.total, mul_comm]
    have twice : (∑ x, t x) + (∑ x, t x) = (2*r) * ∑ x, g x := by
      calc
        _ = (∑ x, t x) + ∑ x, t (p.flip a x) := by rw [(p.flip a).sum_comp t]
        _ = _ := by rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun x _ => add x
    change (∑ x, g x) = _ at ih
    rw [ih] at twice
    rw [card_insert_of_not_mem ha, pow_succ]
    have h : ∀ x, μ x * ∏ i ∈ insert a s, f i x = t x := by
      intro x
      unfold t g
      rw [prod_insert ha]
      ring
    simp_rw [h]
    linarith

/-- A path may carry any score whose square is the product of opposing
scores. Setting it to zero discards an unwanted history for free. -/
theorem overlap [LinearOrder I] [Fintype I] {μ ν score : Ω → ℝ}
    {f g : I → Ω → ℝ} {r : ℝ}
    (left : Paired μ f r) (right : Paired (I := Iᵒᵈ) ν g r)
    (hf : ∀ i x, 0 ≤ f i x) (hg : ∀ i x, 0 ≤ g i x)
    (hm : ∀ x, 0 ≤ μ x) (hn : ∀ x, 0 ≤ ν x)
    (onPath : ∀ x, score x ≠ 0 →
      score x ^ 2 = μ x * ν x * ∏ i, (f i x * g i x)) :
    ∑ x, score x ≤ r ^ Fintype.card I * ((∑ x, μ x) + ∑ x, ν x) / 2 := by
  have bound (x : Ω) : 2 * score x ≤
      μ x * (∏ i, f i x) + ν x * ∏ i, g i x := by
    have ha := mul_nonneg (hm x) (prod_nonneg (s := univ) fun i _ => hf i x)
    have hb := mul_nonneg (hn x) (prod_nonneg (s := univ) fun i _ => hg i x)
    by_cases zero : score x = 0
    · simpa [zero] using add_nonneg ha hb
    have sq := onPath x zero
    rw [prod_mul_distrib] at sq
    apply le_of_sq_le_sq _ (add_nonneg ha hb)
    nlinarith only [sq, sq_nonneg (μ x * (∏ i, f i x) - ν x * ∏ i, g i x)]
  have h := sum_le_sum (s := univ) fun x _ => bound x
  have rev : ∑ x, ν x * ∏ i, g i x = r ^ Fintype.card I * ∑ x, ν x :=
    paired_sum right univ
  rw [← mul_sum, sum_add_distrib, paired_sum left, card_univ, rev] at h
  linarith

end Distinctions.Observer.ReturnPath
