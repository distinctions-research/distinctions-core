module

public import Distinctions.Forgetting.Fluctuation

@[expose] public section

/-!
# A two-bit test with full support

The bits agree with probabilities 3/4 and 1/4 in the two preparations.
Either individual bit is fair in both cases. The agreement test alone
retains the full divergence, despite reporting just one bit.
-/
noncomputable section
namespace Distinctions.Forgetting.Controls
open FiniteProbInfo Finset

def agrees (x : Bool × Bool) : Bool := x.1 == x.2

def pairLaw (favored : Bool) : Law (Bool × Bool) where
  mass x := if agrees x = favored then 3/8 else 1/8
  nonneg _ := by split <;> norm_num
  total := by cases favored <;> norm_num [agrees,Fintype.sum_prod_type,Fintype.sum_bool]

abbrev same := pairLaw true
abbrev opposite := pairLaw false

theorem supported (a b : Bool) : (pairLaw a).Supported (pairLaw b) := by
  intro x _
  simp only [pairLaw]
  split <;> norm_num

theorem divergence : same.kl opposite (supported _ _) = Real.log 3 / 2 := by
  norm_num [Law.kl,same,opposite,pairLaw,agrees,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [one_div,Real.log_inv]
  ring

theorem marginals :
    same.map Prod.fst = opposite.map Prod.fst ∧
    same.map Prod.snd = opposite.map Prod.snd := by
  constructor <;> ext b <;> cases b <;>
    simp only [Law.map,sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,same,opposite,pairLaw] <;>
    norm_num [agrees]

theorem hidden_by_marginal (f : Bool × Bool → Bool)
    (hf : f = Prod.fst ∨ f = Prod.snd) :
    same.visible opposite f (supported _ _) = 0 ∧
    same.hidden opposite f (supported _ _) = Real.log 3 / 2 := by
  have he : same.visible opposite f (supported _ _) = 0 := by
    apply (Law.kl_eq_zero_iff _ _ _).mpr
    rcases hf with rfl | rfl
    · exact marginals.1
    exact marginals.2
  refine ⟨he,?_⟩
  have h := same.kl_chain opposite f (supported _ _)
  rw [divergence,he,zero_add] at h
  exact h.symm

theorem visible_by_agreement :
    same.visible opposite agrees (supported _ _) = Real.log 3 / 2 ∧
    same.hidden opposite agrees (supported _ _) = 0 ∧ 0 < Real.log 3 / 2 := by
  have he : same = same.refresh opposite agrees (supported _ _) := by
    ext ⟨x,y⟩
    cases x <;> cases y <;>
      simp only [Law.refresh,Law.fill,Law.map,sum_filter,Fintype.sum_prod_type,
        Fintype.sum_bool,same,opposite,pairLaw] <;> norm_num [agrees]
  exact ⟨((same.kl_map_eq_iff opposite agrees _).mpr he).trans divergence,
    (same.hidden_zero opposite agrees _).mpr he,
    div_pos (Real.log_pos (by norm_num)) (by norm_num)⟩

theorem unit_mean :
    same.mean (fun i => Real.exp (-same.score opposite (supported _ _) i)) = 1 :=
  (same.fluctuation_iff opposite _).mpr (supported _ _)

end Distinctions.Forgetting.Controls
