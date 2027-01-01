module

public import Distinctions.Forgetting.Replacement

@[expose] public section

/-!
# Conditional laws on live reports

The hidden term is the mean conditional KL. Equality in deterministic data
processing is equivalent to a constant likelihood ratio on each reference
fiber. A report observed only under the reference contributes zero weight.
-/
noncomputable section
open Finset
namespace Distinctions.FiniteProbInfo.Law
variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
  (P Q : Law Ω) (f : Ω → Γ)

def given (j : Γ) (hj : 0 < (P.map f).mass j) : Law Ω where
  mass i := if f i = j then P.mass i / (P.map f).mass j else 0
  nonneg i := by split; exact div_nonneg (P.nonneg _) hj.le; exact le_rfl
  total := by
    rw [← sum_filter]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self hj.ne'

theorem given_supported (h : P.Supported Q) (j : Γ) (hj : 0 < (P.map f).mass j) :
    (P.given f j hj).Supported (Q.given f j (P.map_supported Q f h j hj)) := by
  intro i hi
  by_cases he : f i = j
  · simp only [given,if_pos he,div_pos_iff_of_pos_right hj] at hi
    simp only [given,if_pos he]
    exact div_pos (h i hi) (P.map_supported Q f h j hj)
  simp [given,he] at hi

def conditionalKL (h : P.Supported Q) (j : Γ) : ℝ :=
  if hj : 0 < (P.map f).mass j then
    (P.given f j hj).kl (Q.given f j (P.map_supported Q f h j hj)) (P.given_supported Q f h j hj)
  else 0

theorem conditionalKL_nonneg (h : P.Supported Q) (j : Γ) :
    0 ≤ P.conditionalKL Q f h j := by
  unfold conditionalKL
  split
  · exact kl_nonneg _ _ _
  exact le_rfl

theorem hidden_mean (h : P.Supported Q) :
    P.hidden Q f h = (P.map f).mean (P.conditionalKL Q f h) := by
  unfold hidden kl mean
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_filter]
  unfold conditionalKL
  split
  next hp =>
    have hq := P.map_supported Q f h j hp
    rw [kl,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases he : f i = j
    · simp only [given,refresh,fill,if_true,he,← mul_assoc,mul_div_cancel₀ _ hp.ne']
      rcases (P.nonneg i).eq_or_lt with hz|hi
      · rw [← hz,zero_mul,zero_mul]
      have hiq := h i hi
      congr 2
      field_simp
      ring
    simp [given,he]
  next =>
    rw [mul_zero]
    refine sum_eq_zero fun i _ => ?_
    split
    next he =>
      rcases (P.nonneg i).eq_or_lt with hz|hi
      · rw [← hz,zero_mul]
      have hm := P.report_pos f i hi
      rw [he] at hm
      contradiction
    exact rfl

theorem sufficient_iff (h : P.Supported Q) :
    P.visible Q f h = P.kl Q h ↔ ∀ i k, 0 < Q.mass i → 0 < Q.mass k → f i = f k →
      P.mass i / Q.mass i = P.mass k / Q.mass k := by
  rw [P.kl_map_eq_iff Q f h]
  constructor
  · intro he i k hi hk hik
    have hh (z : Ω) (hz : 0 < Q.mass z) :
        P.mass z / Q.mass z = (P.map f).mass (f z) / (Q.map f).mass (f z) := by
      apply (div_eq_iff hz.ne').mpr
      rw [mul_comm]
      exact congrArg (fun R => R.mass z) he
    rw [hh i hi,hh k hk,hik]
  intro hr
  ext i
  change _ = Q.mass i * ((P.map f).mass (f i) / (Q.map f).mass (f i))
  rcases (Q.nonneg i).eq_or_lt with hq|hq
  · rw [← hq,zero_mul]
    exact le_antisymm (le_of_not_gt (fun hi => (h i hi).ne hq)) (P.nonneg _)
  rw [← mul_div_assoc,eq_div_iff (Q.report_pos f i hq).ne']
  simp only [map,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rcases (Q.nonneg k).eq_or_lt with hz|hp
  · have hp' := le_antisymm (le_of_not_gt (fun hi => (h k hi).ne hz)) (P.nonneg _)
    rw [← hz,hp',mul_zero,mul_zero]
  rw [mul_comm (Q.mass i)]
  exact (div_eq_div_iff hq.ne' hp.ne').mp (hr i k hq hp (mem_filter.mp hk).2.symm)

end Distinctions.FiniteProbInfo.Law
