module

public import Distinctions.Observer.MemorySwitchTape
public import Distinctions.Observer.MemorySwitch
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# How often can the held switch change?

Orient each incident edge with the tested endpoint first. Equilibrium
draws are uniform on all admissible choices of the incident contacts.
The auxiliary bit is fair. Both counts below include it.
-/

namespace Distinctions.Observer.MemorySwitch

open Finset
variable {n k : ℕ} {a b : Bool}

def rests : Contact n k a b → Bool
  | .inl (.inl (u,_)) => u.2.isNone
  | .inl (.inr (⟨_,none⟩,_)) => true
  | .inl (.inr (⟨_,some (.inl _)⟩,_)) => false
  | .inl (.inr (⟨_,some (.inr _)⟩,_)) => true
  | .inr _ => false

def slack (n k : ℕ) := (k+8)*(n+4)

/-- Resting at the tested endpoint always leaves the same count. -/
theorem slack_count (n k : ℕ) (a b : Bool) :
    ∑ x : Contact n k a b, (if rests x then 1 else 0 : ℕ) = slack n k := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,Fintype.sum_option,Fintype.sum_sum_type,rests,
    Option.isNone_none,Option.isNone_some, Bool.false_eq_true,ite_true,ite_false,
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,history_count, mul_zero,
    zero_add,add_zero,mul_one]
  cases b <;> simp [Letter,Fintype.sum_prod_type,Fintype.sum_bool,settings,slack] <;> ring

variable {I : Type} [Fintype I] [DecidableEq I]

def release (n k : ℕ) (a : Bool) (s : I → Bool)
    (c : ∀ i, Contact n k a (s i)) := decide (∀ i, rests (c i) = true)

/-- Count the actual changes under the controlled exchange. -/
theorem flips (n k : ℕ) (a : Bool) (s : I → Bool) :
    ∑ c : ∀ i, Contact n k a (s i), ∑ y : Bool,
      (if (hold (release n k a s c) (a,y)).1 ≠ a then 1 else 0 : ℕ) =
    slack n k ^ Fintype.card I := by
  have h := Fintype.prod_sum (fun i (x : Contact n k a (s i)) =>
    (if rests x then 1 else 0 : ℕ))
  simp only [slack_count,prod_const,card_univ] at h
  rw [h]
  apply sum_congr rfl
  intro c _
  by_cases ht : ∀ i, rests (c i) = true
  · simp [hold,release,ht,Fintype.sum_bool]
    cases a <;> decide
  · obtain ⟨i,hi⟩ := not_forall.mp ht
    have hn : ¬ ∀ j, rests (c j) = true := fun hf => hi (hf i)
    rw [prod_eq_zero (mem_univ i) (if_neg hi)]
    simp [hold,release,hn]

theorem attempts (n k : ℕ) (a : Bool) (s : I → Bool) :
    Fintype.card ((∀ i, Contact n k a (s i)) × Bool) =
    (base n k + gain n k) ^ (univ.filter (fun i => a = s i)).card *
    base n k ^ (univ.filter (fun i => a ≠ s i)).card * 2 := by
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_bool,
      ← prod_filter_mul_prod_filter_not univ (fun i => a = s i)]
  congr 1
  congr 1
  · rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [contact_count,if_pos (mem_filter.mp hi).2]
  · rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [contact_count,if_neg (mem_filter.mp hi).2,add_zero]

end Distinctions.Observer.MemorySwitch
