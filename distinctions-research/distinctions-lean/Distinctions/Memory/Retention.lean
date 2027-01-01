module

public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# Advantage of separated readers

*What a Memory Must Do* §25. The input sign is fair. Each local decoder
may use a randomized rule, even one chosen separately on each branch
of a revealed lottery. We optimize these rules explicitly. The premise
from §24 concerns the conditional observation laws only. Readers whose
groups miss the unique dependent wire have identical laws for both signs.
-/

noncomputable section
namespace Distinctions.Memory.Retention
open FiniteProbInfo

variable {R J Ω W : Type*} [Fintype R] [Fintype J] [Fintype Ω]

/-- Probability of guessing true after a local observation. -/
structure Rule (R : Type*) where
  guess : R → ℝ
  bounds : ∀ r, 0 ≤ guess r ∧ guess r ≤ 1

def advantage (p q : Law R) (f : Rule R) :=
  p.mean f.guess - q.mean f.guess

/-- Success conditioned on a fair prior. -/
def success (p q : Law R) (f : Rule R) :=
  (p.mean f.guess + q.mean (fun r => 1 - f.guess r)) / 2

theorem success_eq (p q : Law R) (f : Rule R) :
    success p q f = (1 + advantage p q f)/2 := by
  rw [success, Law.mean_sub, Law.mean_const, advantage]
  ring

def bayes (p q : Law R) : Rule R where
  guess r := if q.mass r ≤ p.mass r then 1 else 0
  bounds := by intro; split <;> norm_num

def best (p q : Law R) := advantage p q (bayes p q)

theorem optimal (p q : Law R) (f : Rule R) : advantage p q f ≤ best p q := by
  simp only [best, advantage, Law.mean, ← Finset.sum_sub_distrib, ← sub_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [bayes]
  split
  · exact mul_le_mul_of_nonneg_left (f.bounds r).2 (sub_nonneg.mpr (by assumption))
  · rw [mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by linarith)) (f.bounds r).1

theorem best_bounds (p q : Law R) : 0 ≤ best p q ∧ best p q ≤ 1 := by
  constructor
  · let f : Rule R := ⟨fun _ => 0, fun _ => ⟨le_rfl,zero_le_one⟩⟩
    simpa [advantage, f] using optimal p q f
  · have hq := q.mean_nonneg (bayes p q).guess (fun r => ((bayes p q).bounds r).1)
    have hp : p.mean (bayes p q).guess ≤ p.mean (fun _ => 1) :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left ((bayes p q).bounds r).2 (p.nonneg r)
    rw [p.mean_const] at hp
    exact (sub_le_self _ hq).trans hp

@[simp] theorem best_same (p : Law R) : best p p = 0 := sub_self _

/-- The lottery is independent of the encoded bit. No assumption about
independence among readers or about the quality of an affected readout. -/
structure Routing (Ω J W R : Type*) [Fintype Ω] [Fintype R] where
  lottery : Law Ω
  wire : Ω → W
  receives : J → W → Prop
  disjoint : ∀ i j w, receives i w → receives j w → i = j
  view : Ω → J → Bool → Law R
  unaffected : ∀ t i, ¬receives i (wire t) → view t i true = view t i false

namespace Routing

variable (A : Routing Ω J W R)

def localAdv (t : Ω) (j : J) := best (A.view t j true) (A.view t j false)

def public (j : J) := (1 + A.lottery.mean fun t => A.localAdv t j)/2

omit [Fintype J] in
/-- A reader missing the dependent wire is exactly at chance on that branch. -/
theorem zero_of_miss (t : Ω) (j : J) (h : ¬A.receives j (A.wire t)) :
    A.localAdv t j = 0 := by rw [localAdv, A.unaffected t j h, best_same]

theorem branch_budget (t : Ω) : ∑ j, A.localAdv t j ≤ 1 := by
  by_cases h : ∃ j, A.receives j (A.wire t)
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single j]
    · exact (best_bounds _ _).2
    · exact fun i _ hi => A.zero_of_miss t i fun he => hi (A.disjoint _ _ _ he hj)
    · simp
  · rw [Finset.sum_eq_zero (fun i _ => A.zero_of_miss t i (not_exists.mp h i))]
    exact zero_le_one

theorem public_budget : ∑ j, (2 * A.public j - 1) ≤ 1 := by
  have he (j) : 2 * A.public j - 1 = A.lottery.mean (fun t => A.localAdv t j) := by
    unfold public
    ring
  simp only [he,Law.mean]
  rw [Finset.sum_comm]
  refine le_trans ?_ A.lottery.total.le
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (A.lottery.nonneg t) (A.branch_budget t)

/-- Marginal law seen without the branch label. -/
def pooled (j : J) (b : Bool) : Law R where
  mass r := A.lottery.mean fun t => (A.view t j b).mass r
  nonneg r := A.lottery.mean_nonneg _ fun t => (A.view t j b).nonneg r
  total := by
    unfold Law.mean
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Law.total, mul_one]

def hidden (j : J) := (1 + best (A.pooled j true) (A.pooled j false))/2

omit [Fintype J] in
theorem pooled_mean (j : J) (b : Bool) (f : R → ℝ) :
    (A.pooled j b).mean f = A.lottery.mean fun t => (A.view t j b).mean f := by
  simp only [pooled, Law.mean, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

omit [Fintype J] in
theorem hidden_le_public (j : J) : A.hidden j ≤ A.public j := by
  rw [hidden, public]
  refine div_le_div_of_nonneg_right (add_le_add le_rfl ?_) (by norm_num)
  unfold best advantage
  rw [pooled_mean, pooled_mean, ← Law.mean_sub]
  exact Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (optimal _ _ _) (A.lottery.nonneg t)

theorem hidden_budget : ∑ j, (2 * A.hidden j - 1) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) A.public_budget
  exact sub_le_sub (mul_le_mul_of_nonneg_left (A.hidden_le_public j) (by norm_num)) le_rfl

theorem two_readers (B : Routing Ω Bool W R) :
    (B.public true + B.public false)/2 ≤ 3/4 ∧
    (B.hidden true + B.hidden false)/2 ≤ 3/4 := by
  have hp := B.public_budget
  have hh := B.hidden_budget
  rw [Fintype.sum_bool] at hp hh
  constructor <;> linarith only [hp,hh]

end Routing


omit [Fintype J] in
/-- The public value is achieved by a separate decision rule on each
branch and bounds every randomized branch-dependent strategy. -/
theorem public_optimum (A : Routing Ω J W R) (j : J) :
    IsGreatest (Set.range fun f : Ω → Rule R =>
      A.lottery.mean (fun t => success (A.view t j true) (A.view t j false) (f t)))
      (A.public j) := by
  let g := fun t => bayes (A.view t j true) (A.view t j false)
  have he : A.lottery.mean (fun t => success (A.view t j true) (A.view t j false) (g t)) =
      A.public j := by
    simp only [success_eq, Law.mean, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul,
      mul_add, mul_one, Finset.sum_add_distrib, Law.total, Routing.public, Routing.localAdv,
      best, g]
  refine ⟨⟨g,he⟩,?_⟩
  rintro _ ⟨f,rfl⟩
  rw [← he]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (A.lottery.nonneg t)
  simp only [success_eq]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (optimal _ _ _)) (by norm_num)

omit [Fintype J] in
theorem hidden_optimum (A : Routing Ω J W R) (j : J) :
    IsGreatest (Set.range (success (A.pooled j true) (A.pooled j false))) (A.hidden j) := by
  refine ⟨⟨bayes _ _,success_eq _ _ _⟩,?_⟩
  rintro _ ⟨f,rfl⟩
  rw [success_eq, Routing.hidden]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (optimal _ _ _)) (by norm_num)

private def certain (b : Bool) : Law Bool where
  mass r := if r = b then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

private def repeatBit : Rule Bool where
  guess b := if b then 1 else 0
  bounds b := by cases b <;> norm_num

private theorem repeat_success (b : Bool) : (certain b).mean repeatBit.guess = repeatBit.guess b := by
  simp [certain, Law.mean, ite_mul]

variable [DecidableEq J]

/-- The sole data wire starts at s, all other inputs are false. Branch t
performs a genuine permutation, swapping s with the selected reader t. -/
def swapLottery (p : Law J) (s : J) : Routing J J J Bool where
  lottery := p
  wire t := t
  receives i w := i = w
  disjoint _ _ _ hi hj := hi.trans hj.symm
  view t i b := certain (if Equiv.swap s t i = s then b else false)
  unaffected t i h := by
    have hn : Equiv.swap s t i ≠ s := fun he => h
      ((Equiv.swap s t).injective (he.trans (Equiv.swap_apply_right s t).symm))
    simp [hn]

private theorem swap_view (p : Law J) (s t j : J) (b : Bool) :
    (swapLottery p s).view t j b = certain (if j = t then b else false) := by
  have he : Equiv.swap s t j = s ↔ j = t := by
    constructor
    · exact fun he => (Equiv.swap s t).injective (he.trans (Equiv.swap_apply_right s t).symm)
    · rintro rfl
      exact Equiv.swap_apply_right _ _
  simp [swapLottery, he]

/-- Arbitrary allocations of a unit advantage are attained, even when
the lottery result is not disclosed. -/
theorem allocate (p : Law J) (s j : J) :
    (swapLottery p s).public j = (1 + p.mass j)/2 ∧
    (swapLottery p s).hidden j = (1 + p.mass j)/2 := by
  have hbranch (t) : (swapLottery p s).localAdv t j = if j = t then 1 else 0 := by
    rw [Routing.localAdv,swap_view,swap_view]
    split
    · norm_num [best,advantage,Law.mean,bayes,certain,Fintype.sum_bool]
    · exact best_same _
  have hpub : (swapLottery p s).public j = (1 + p.mass j)/2 := by
    simp only [Routing.public, Law.mean, hbranch]
    simp [swapLottery,mul_ite]
  refine ⟨hpub,le_antisymm (((swapLottery p s).hidden_le_public j).trans_eq hpub) ?_⟩
  have h := (hidden_optimum (swapLottery p s) j).2 (Set.mem_range_self repeatBit)
  rw [success_eq,advantage,Routing.pooled_mean,Routing.pooled_mean] at h
  simp only [swap_view, repeat_success] at h
  simpa [swapLottery,repeatBit,Law.mean,mul_ite] using h

def coin : Law Bool where
  mass _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num

theorem fair_swap (j : Bool) :
    (swapLottery coin false).public j = 3/4 ∧ (swapLottery coin false).hidden j = 3/4 := by
  simpa [show (1 + coin.mass j)/2 = 3/4 by norm_num [coin]] using allocate coin false j

end Distinctions.Memory.Retention
