module

public import Distinctions.Observer.SustainBridge
public import Distinctions.Observer.SustainCoverage

@[expose] public section

/-!
# Turnover, orientation and payment on the same draw

Coverage puts zero weight on repeated positions. The census instead
restricts to distinct triples. We identify the two sums after reordering
each draw, retaining the correlation between exchange and payment.
-/

noncomputable section
namespace Distinctions.Observer.Recruit.MixedSites

open Finset Sampling

variable {I : Type*}

/-- One unit is due at every attempt. A hit transfers three more units
in the direction set by the incoming charge. -/
def cash (s : Population I) (w : Trial I) : ℤ :=
  let (x,y,z,a,c) := w
  if Census.accepts (s.1 y) (s.1 z) (s.1 x) a c then Census.payment c else -1

/-- The coverage process lists the target first, while the census lists the peers first. -/
def reorder : Bool × Census.Draw I ≃ Trial I where
  toFun
    | (c,(y,z,x),a) => (x,y,z,a,c)
  invFun
    | (x,y,z,a,c) => (c,(y,z,x),a)
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq I]

theorem signs_change (s : Population I) (c : Bool) (t : Census.Draw I) :
    (change s (reorder (c,t))).1 = Census.update s.1 c t := by
  rcases t with ⟨⟨y,z,x⟩,a⟩
  change (change s (x,y,z,a,c)).1 = _
  by_cases hit : Census.accepts (s.1 y) (s.1 z) (s.1 x) a c
  · unfold Census.accepts at hit
    simp [change, Census.update, Census.rule, Census.accepts, hit]
  · unfold Census.accepts at hit
    simp [change, Census.update, Census.rule, Census.accepts, hit]

variable [Fintype I]

def count (s : Population I) (b : Bool) : ℤ := Census.number s.1 b

def fraction (c : Bool) : ℝ := if c then 1-1/64 else 1/64

theorem weight (c : Bool) (t : Census.Draw I) :
    price (reorder (c,t)) =
      if t ∈ Census.samples I then fraction c / (Census.samples I).card else 0 := by
  rcases t with ⟨⟨y,z,x⟩,a⟩
  have same : ((y,z,x),a) ∈ Census.samples I ↔
      y ∈ peers x ∧ z ∈ (peers x).erase y := by
    simp [Census.samples, Census.triples, peers, ne_comm, and_comm, and_left_comm, and_assoc]
  change price (x,y,z,a,c) = _
  simp only [price, same]
  by_cases first : y ∈ peers x
  · by_cases second : z ∈ (peers x).erase y
    · simp only [if_pos first, if_pos second, if_pos (And.intro first second),
        Census.sample_count, Nat.cast_mul, Nat.cast_ofNat, Census.cast_ordered]
      have e (n : ℝ) : denominator n = 128 * Census.denominator n := by
        unfold denominator Census.denominator
        ring
      rw [e, div_mul_eq_div_div, div_mul_eq_div_div]
      cases c <;> norm_num [fraction]
    · simp [first, second]
  · simp [first]

theorem one_branch (s : Population I) (b c : Bool) (g : ℤ → ℤ → ℝ) :
    (∑ t : Census.Draw I, price (reorder (c,t)) *
       g (count (change s (reorder (c,t))) b - count s b) (cash s (reorder (c,t)))) =
      Census.branch (fraction c) s.1 c b g := by
  have cost (t : Census.Draw I) : cash s (reorder (c,t)) =
      if Census.hit s.1 c t then Census.payment c else -1 := rfl
  simp only [weight, count, signs_change, cost, ite_mul, zero_mul]
  rw [← sum_filter, show univ.filter (fun t => t ∈ Census.samples I) =
      Census.samples I by ext; simp, ← mul_sum, Census.branch]
  unfold Census.payoff
  ring

/-- The joint law of the two increments is independent of the survival flags. -/
theorem joint (s : Population I) (b : Bool) (g : ℤ → ℤ → ℝ) (n : ℤ)
    (pos : 1 ≤ n) (size : (Fintype.card I : ℤ) = 32*n) :
    ∑ w : Trial I, price w * g (count (change s w) b - count s b) (cash s w) =
      (kernel n (count s b)).avg g := by
  rw [← Equiv.sum_comp reorder (fun w => price w *
    g (count (change s w) b - count s b) (cash s w)), Fintype.sum_prod_type, Fintype.sum_bool,
    one_branch, one_branch]
  change Census.observe (1/64) s.1 b g = _
  have total := Census.population s.1 b
  have other : (Census.number s.1 (!b) : ℤ) = 32*n-count s b := by unfold count; omega
  have second : (Census.number s.1 (!b) : ℝ) = ((32*n-count s b : ℤ) : ℝ) := by
    exact_mod_cast other
  rw [actual_law _ _ _ _ (by omega), second, kernel]
  simp [count]

end Distinctions.Observer.Recruit.MixedSites
