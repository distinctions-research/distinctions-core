module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A finite price for a missing quiet word

An injective output has at least the launch capacity. Suppose just as many
quiet words as input words fit in each block. Every block must pay for one
particular launch word, or for one particular quiet output word. All other
nonquiet outputs also incur a charge. Neither the choice of branch nor the
word need be the same across blocks. The proof compares a product of weights
with the total number of inputs. Nothing requires independent outputs.
-/

noncomputable section
namespace Distinctions.Observer.WitnessMerge.Price

open Finset Real
variable {I A W : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype W]

/-- Densities are relative to the uniform measure. Divide by the number of
launches to obtain their relative entropy in nats. -/
def cost (p : (I → A) → ℝ) := ∑ x, p x * log (p x)

/-- Sum over all outputs after dropping the image restriction. -/
theorem capital (f : (I → A) → (I → W)) (inj : Function.Injective f)
    (p : (I → A) → ℝ) (nn : ∀ x, 0 ≤ p x)
    (total : ∑ x, p x = Fintype.card (I → A))
    (b : I → W → ℝ) (pos : ∀ i w, 0 < b i w)
    (spent : ∀ i, ∑ w, b i w ≤ Fintype.card A) :
    (∑ x, p x * ∑ i, log (b i (f x i))) ≤ cost p := by
  classical
  let v (y : I → W) := ∏ i, b i (y i)
  have hv (y : I → W) : 0 < v y := prod_pos fun i _ => pos i _
  have budget : ∑ x, v (f x) ≤ (Fintype.card (I → A) : ℝ) := by
    calc
      _ = ∑ y ∈ univ.image f, v y := (sum_image (fun _ _ _ _ h => inj h)).symm
      _ ≤ ∑ y, v y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => (hv y).le
      _ = ∏ i, ∑ w, b i w := (Fintype.prod_sum b).symm
      _ ≤ ∏ _i : I, (Fintype.card A : ℝ) :=
        prod_le_prod (fun i _ => sum_nonneg fun w _ => (pos i w).le) (fun i _ => spent i)
      _ = _ := by simp [Fintype.card_fun]
  have compare (x : I → A) :
      p x * (∑ i, log (b i (f x i))) ≤ p x * log (p x) + v (f x) - p x := by
    have e : log (v (f x)) = ∑ i, log (b i (f x i)) :=
      log_prod _ _ (fun i _ => (pos i _).ne')
    rw [← e]
    rcases (nn x).eq_or_lt with hx|hx
    · rw [← hx]
      simpa using (hv (f x)).le
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hv (f x)) hx)) hx.le
    rw [log_div (hv _).ne' hx.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at h
    linarith
  have all := sum_le_sum (s := univ) fun x _ => compare x
  rw [sum_sub_distrib, sum_add_distrib, total] at all
  unfold cost
  linarith

/-- Move an optional quiet symbol out of the cheap class. -/
theorem bet {q m : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (sz : (Fintype.card W : ℝ) = m)
    (good : W → Prop) [DecidablePred good]
    {s : ℝ} (hs : s ≤ 1) (count : (∑ w, if good w then (1:ℝ) else 0) = q - s) :
    ∃ v : W → ℝ, (∀ w, 0 < v w) ∧ (∑ w, v w) ≤ q ∧
      ∀ w c, 0 ≤ c → (¬good w → 1 ≤ c) →
      (s-1/2) / q - log (2*m) * c ≤ log (v w) := by
  classical
  let d := 1 - (s-1/2) / q
  let u := 1 / (2*m)
  have pq : 0 < q := by linarith
  have pm : 0 < m := by linarith
  have hm' : 0 < 2*m := by linarith
  have hd : 0 < d := sub_pos.mpr ((div_lt_iff₀ pq).mpr (by linarith))
  have hu : 0 < u := by unfold u; positivity
  let a (w : W) := if good w then (1:ℝ) else u
  have ha (w : W) : 0 < a w := by unfold a; split <;> positivity
  refine ⟨fun w => a w / d, fun w => div_pos (ha w) hd, ?_, ?_⟩
  · rw [← sum_div, div_le_iff₀ hd]
    have e (w : W) : a w ≤
        (if good w then (1:ℝ) else 0) + u := by
      by_cases g : good w
      · simp [a,g,hu.le]
      simp [a,g]
    have h := sum_le_sum (s := univ) fun w _ => e w
    rw [sum_add_distrib, count, sum_const, card_univ, nsmul_eq_mul, sz] at h
    apply h.trans
    unfold d u
    have e' : m * (1 / (2*m)) = 1/2 := by
      rw [← mul_div_assoc, mul_one, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    rw [e', mul_sub, mul_one, mul_div_cancel₀ _ pq.ne']
    linarith
  · intro w c hc paid
    rw [log_div (ha w).ne' hd.ne']
    have hd' : log d ≤ -((s-1/2)/q) := by
      have h := log_le_sub_one_of_pos hd
      unfold d at *
      linarith
    have hl : 0 ≤ log (2*m) := log_nonneg (by linarith)
    unfold a
    split
    · rw [log_one]
      linarith [mul_nonneg hl hc]
    · rename_i bad
      have h : 1 ≤ c := paid bad
      unfold u
      rw [log_div one_ne_zero hm'.ne', log_one]
      linarith [mul_le_mul_of_nonneg_left h hl]

end Distinctions.Observer.WitnessMerge.Price
