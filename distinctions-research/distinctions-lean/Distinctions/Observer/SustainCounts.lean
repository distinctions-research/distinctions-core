module

public import Mathlib.Tactic.Tauto
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The exact count transition for ordered samples without replacement

A draw names the two peers y,z and the outgoing site x, in that order.
The candidate sign is fair. In the charged branch it has to match both
peers. In the spent branch the outgoing sign must match both peers.
We count actual draws, including hits that leave the orientation unchanged.
-/

noncomputable section

namespace Distinctions.Observer.Census

open Finset

variable {I : Type*} [DecidableEq I]

abbrev Triple (I : Type*) := I × I × I

/-- Two peers drawn from A, then an outgoing site drawn from B. -/
def triples (A B : Finset I) : Finset (Triple I) :=
  (A ×ˢ A ×ˢ B).filter fun t => t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1

theorem count_triples (A B : Finset I) :
    (triples A B).card = ∑ y ∈ A, ∑ z ∈ A.erase y, ((B.erase y).erase z).card := by
  simp only [triples, card_filter, sum_product]
  apply sum_congr rfl
  intro y _
  rw [← filter_ne', sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases zy : z = y
  · simp [zy]
  simp only [zy, ne_eq, not_false_eq_true, true_and, if_true]
  rw [← filter_ne', ← filter_ne', filter_filter, card_filter]

/-- All three have the same orientation, including pools of size 0, 1 or 2. -/
theorem same (A : Finset I) :
    (triples A A).card = A.card * (A.card-1) * (A.card-2) := by
  rw [count_triples, Nat.mul_assoc]
  calc
    _ = ∑ _y ∈ A, (A.card-1) * (A.card-2) := by
      apply sum_congr rfl
      intro y hy
      calc
        _ = ∑ _z ∈ A.erase y, (A.card-2) := by
          apply sum_congr rfl
          intro z hz
          rw [card_erase_of_mem hz, card_erase_of_mem hy]
          omega
        _ = _ := by rw [sum_const, card_erase_of_mem hy, smul_eq_mul]
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Two matching peers and the opposite outgoing orientation. -/
theorem mixed (A B : Finset I) (sep : Disjoint A B) :
    (triples A B).card = A.card * (A.card-1) * B.card := by
  rw [count_triples, Nat.mul_assoc]
  calc
    _ = ∑ _y ∈ A, (A.card-1) * B.card := by
      apply sum_congr rfl
      intro y hy
      rw [erase_eq_of_not_mem (disjoint_left.mp sep hy)]
      calc
        _ = ∑ _z ∈ A.erase y, B.card := by
          apply sum_congr rfl
          intro z hz
          rw [erase_eq_of_not_mem (disjoint_left.mp sep (mem_of_mem_erase hz))]
        _ = _ := by rw [sum_const, card_erase_of_mem hy, smul_eq_mul]
    _ = _ := by rw [sum_const, smul_eq_mul]

variable [Fintype I]

def pool (s : I → Bool) (b : Bool) := univ.filter fun x => s x = b
def number (s : I → Bool) (b : Bool) := (pool s b).card

omit [DecidableEq I] in
theorem apart (s : I → Bool) (b : Bool) : Disjoint (pool s b) (pool s (!b)) := by
  rw [disjoint_left]
  intro x hx hn
  simp [pool] at hx hn
  rw [hx] at hn
  cases b <;> contradiction

theorem population (s : I → Bool) (b : Bool) :
    number s b + number s (!b) = Fintype.card I := by
  have hp : pool s b ∪ pool s (!b) = univ := by
    ext x
    simp only [pool, mem_union, mem_filter, mem_univ, true_and]
    cases s x <;> cases b <;> decide
  rw [number, number, ← card_union_of_disjoint (apart s b), hp, card_univ]

abbrev Draw (I : Type*) := Triple I × Bool

def samples (I : Type*) [DecidableEq I] [Fintype I] : Finset (Draw I) :=
  triples univ univ ×ˢ univ

def ordered (n : ℕ) := n * (n-1) * (n-2)

theorem sample_count :
    (samples I).card = 2 * ordered (Fintype.card I) := by
  rw [samples, card_product, same, card_univ, card_univ, Fintype.card_bool,
    ordered, Nat.mul_comm _ 2]

/-- The probe is the candidate a when charged and the old occupant x when spent. -/
def accepts (y z x a charged : Bool) : Prop :=
  y = (if charged then a else x) ∧ z = (if charged then a else x)

instance (y z x a charged : Bool) : Decidable (accepts y z x a charged) := by
  unfold accepts
  infer_instance

def rule (y z x a charged : Bool) : Bool :=
  if accepts y z x a charged then a else x

def update (s : I → Bool) (charged : Bool) (t : Draw I) : I → Bool :=
  let (y,z,x) := t.1
  Function.update s x (rule (s y) (s z) (s x) t.2 charged)

private theorem pool_update (s : I → Bool) (x : I) (a b : Bool) :
    pool (Function.update s x a) b =
    if a = b then insert x (pool s b) else (pool s b).erase x := by
  ext i
  by_cases h : i = x
  · subst i
    by_cases ab : a = b <;> simp [pool, ab]
  by_cases ab : a = b <;> simp [pool, ab, h]

theorem increase (s : I → Bool) (x : I) (a b : Bool) :
    number s b < number (Function.update s x a) b ↔ a = b ∧ s x = !b := by
  unfold number
  rw [pool_update]
  by_cases ab : a = b
  · rw [if_pos ab, card_insert_eq_ite]
    simp only [pool, mem_filter, mem_univ, true_and, ab]
    cases s x <;> cases b <;> simp
  · rw [if_neg ab]
    exact iff_of_false (not_lt_of_ge card_erase_le) (fun h => ab h.1)

/-- Every draw contributes exactly one of these three possible new counts. -/
theorem steps (s : I → Bool) (charged b : Bool) (t : Draw I) :
    let k := number s b
    let n := number (update s charged t) b
    n = k ∨ n = k+1 ∨ n+1 = k := by
  rcases t with ⟨⟨y,z,x⟩,a⟩
  simp only [update, number, pool_update]
  split
  · rw [card_insert_eq_ite]
    split <;> omega
  · rw [card_erase_eq_ite]
    split
    · have pos := card_pos.mpr (show (pool s b).Nonempty from ⟨x, by assumption⟩)
      omega
    · omega

def gains (s : I → Bool) (charged b : Bool) : Finset (Draw I) :=
  (samples I).filter fun t => number s b < number (update s charged t) b

theorem gain_event (s : I → Bool) (charged b : Bool) :
    gains s charged b =
      triples (pool s (if charged then b else !b)) (pool s (!b)) ×ˢ {b} := by
  have changes : ∀ y z x a c b : Bool,
      rule y z x a c = b ∧ x = !b ↔
      y = (if c then b else !b) ∧ z = (if c then b else !b) ∧ x = !b ∧ a = b := by
    decide
  ext ⟨⟨y,z,x⟩,a⟩
  simp only [gains, samples, triples, mem_filter, mem_product, mem_univ, true_and,
    and_true, update, increase, changes, pool, mem_singleton]
  tauto

theorem charged_gains (s : I → Bool) (b : Bool) :
    (gains s true b).card =
    number s b * (number s b - 1) * number s (!b) := by
  rw [gain_event, card_product, card_singleton, Nat.mul_one]
  exact mixed _ _ (apart s b)

theorem spent_gains (s : I → Bool) (b : Bool) :
    (gains s false b).card = ordered (number s (!b)) := by
  rw [gain_event, card_product, card_singleton, Nat.mul_one]
  exact same _

/-- The count in the opposite orientation decreases by the same amount. -/
theorem decrease_iff (s : I → Bool) (charged b : Bool) (t : Draw I) :
    number (update s charged t) b < number s b ↔
    number s (!b) < number (update s charged t) (!b) := by
  have old := population s b
  have new := population (update s charged t) b
  omega

def hit (s : I → Bool) (charged : Bool) (t : Draw I) : Prop :=
  accepts (s t.1.1) (s t.1.2.1) (s t.1.2.2) t.2 charged

instance (s : I → Bool) (c : Bool) (t : Draw I) : Decidable (hit s c t) := by
  unfold hit
  infer_instance

/-- A replacement may be a real exchange even when the sign is unchanged. -/
def steady (s : I → Bool) (charged : Bool) : Finset (Draw I) :=
  (samples I).filter fun t => hit s charged t ∧ s t.1.2.2 = t.2

def misses (s : I → Bool) (charged : Bool) : Finset (Draw I) :=
  (samples I).filter fun t => ¬hit s charged t

theorem steady_update (s : I → Bool) (charged : Bool) (t : Draw I)
    (h : t ∈ steady s charged ∪ misses s charged) : update s charged t = s := by
  rcases t with ⟨⟨y,z,x⟩,a⟩
  have r : rule (s y) (s z) (s x) a charged = s x := by
    rcases mem_union.mp h with yes | no
    · have e := (mem_filter.mp yes).2
      exact (if_pos e.1).trans e.2.symm
    · exact if_neg (mem_filter.mp no).2
  simp [update, r]

private def still (s : I → Bool) (b : Bool) : Finset (Draw I) :=
  triples (pool s b) (pool s b) ×ˢ {b}

private theorem still_count (s : I → Bool) (b : Bool) :
    (still s b).card = ordered (number s b) := by
  rw [still, card_product, card_singleton, Nat.mul_one]
  exact same _

theorem steady_count (s : I → Bool) (charged b : Bool) :
    (steady s charged).card = ordered (number s b) + ordered (number s (!b)) := by
  have split : steady s charged = still s b ∪ still s (!b) := by
    ext ⟨⟨y,z,x⟩,a⟩
    have localHit : accepts (s y) (s z) (s x) a charged ∧ s x = a ↔
        s y = a ∧ s z = a ∧ s x = a := by
      exact (show ∀ u v w a c : Bool, accepts u v w a c ∧ w = a ↔
        u = a ∧ v = a ∧ w = a by decide) _ _ _ _ _
    simp only [steady, hit, samples, triples, mem_filter, mem_product, mem_univ, true_and,
      and_true, localHit, still, mem_union, mem_singleton, pool]
    have casesAB : a = b ∨ a = !b := by cases a <;> cases b <;> decide
    rcases casesAB with ha | ha <;> rw [ha] <;> cases b <;> simp <;> tauto
  have disj : Disjoint (still s b) (still s (!b)) := by
    rw [disjoint_left]
    intro x hx hy
    have k := (mem_singleton.mp (mem_product.mp hx).2).symm.trans
      (mem_singleton.mp (mem_product.mp hy).2)
    cases b <;> contradiction
  rw [split, card_union_of_disjoint disj, still_count, still_count]

/-- Gaining one sign, losing one, replacing without change and missing
partition all ordered samples with a fair candidate. -/
theorem partition (s : I → Bool) (charged b : Bool) :
    (gains s charged b).card + (gains s charged (!b)).card +
      (steady s charged).card + (misses s charged).card = (samples I).card := by
  simp only [gains, steady, misses, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  have one : ∀ y z x a c u : Bool,
      (if rule y z x a c = u ∧ x = !u then 1 else 0) +
      (if rule y z x a c = !u ∧ x = !(!u) then 1 else 0) +
      (if accepts y z x a c ∧ x = a then 1 else 0) +
      (if ¬accepts y z x a c then 1 else 0) = (1 : ℕ) := by decide
  exact (sum_congr rfl (fun t _ => by
    simp only [update, hit, increase]
    exact one _ _ _ _ _ _)).trans (by simp)


/-! ## Frequencies on the population

The sample weight includes the branch probability. The algebraic
expressions agree even at empty sign pools, where natural subtraction
truncates. A probability experiment requires at least three sites.
-/

def denominator (n : ℝ) := n * (n-1) * (n-2)
def opposed (k l : ℝ) := k * (k-1) * l / denominator (k+l)
def unanimous (k l : ℝ) := k * (k-1) * (k-2) / denominator (k+l)

theorem cast_ordered (n : ℕ) : (ordered n : ℝ) = denominator n := by
  rcases n with _|_|n
  · norm_num [ordered, denominator]
  · norm_num [ordered, denominator]
  · simp only [ordered, denominator, Nat.succ_sub_one, Nat.succ_sub_succ_eq_sub,
      Nat.sub_zero, Nat.cast_mul, Nat.cast_succ]
    ring

private theorem cast_pairs (n l : ℕ) :
    ((n * (n-1) * l : ℕ) : ℝ) = (n : ℝ) * (n-1) * l := by
  cases n <;> simp

omit [DecidableEq I] in
theorem cast_population (s : I → Bool) (b : Bool) :
    (Fintype.card I : ℝ) = number s b + (number s (!b) : ℝ) := by
  classical
  exact_mod_cast (population s b).symm

theorem enough (n : 3 ≤ Fintype.card I) : 0 < ((samples I).card : ℝ) := by
  apply Nat.cast_pos.mpr
  rw [sample_count, ordered]
  exact Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))

def weight (p : ℝ) (events : Finset (Draw I)) :=
  p * (events.card : ℝ) / (samples I).card

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (events : Finset (Draw I)) :
    0 ≤ weight p events :=
  div_nonneg (mul_nonneg hp (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem normalized (p : ℝ) (s : I → Bool) (c b : Bool) (n : 3 ≤ Fintype.card I) :
    weight p (gains s c b) + weight p (gains s c (!b)) +
    weight p (steady s c) + weight p (misses s c) = p := by
  simp only [weight, ← add_div, ← mul_add, ← Nat.cast_add, partition]
  exact mul_div_cancel_right₀ _ (enough n).ne'

theorem forward (p : ℝ) (s : I → Bool) (b : Bool) :
    weight p (gains s true b) = p/2 * opposed (number s b) (number s (!b)) := by
  rw [weight, charged_gains, sample_count, cast_pairs, Nat.cast_mul, Nat.cast_ofNat,
    cast_ordered, cast_population s b, opposed]
  rw [div_mul_eq_div_div]
  ring

theorem reverse (p : ℝ) (s : I → Bool) (b : Bool) :
    weight p (gains s false b) = p/2 * unanimous (number s (!b)) (number s b) := by
  rw [weight, spent_gains, sample_count, Nat.cast_mul, Nat.cast_ofNat, cast_ordered,
    cast_ordered, cast_population s b, unanimous, add_comm (number s (!b) : ℝ)]
  rw [div_mul_eq_div_div]
  unfold denominator
  ring

theorem neutral (p : ℝ) (s : I → Bool) (charged b : Bool) :
    weight p (steady s charged) =
    p/2 * (unanimous (number s b) (number s (!b)) +
           unanimous (number s (!b)) (number s b)) := by
  rw [weight, steady_count s charged b, sample_count, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_add, cast_ordered, cast_ordered, cast_ordered, cast_population s b,
    unanimous, unanimous, add_comm (number s (!b) : ℝ), div_mul_eq_div_div]
  unfold denominator
  ring

/-- In this notation p is the probability of a charged candidate. -/
def gain (s : I → Bool) (p : ℝ) (b : Bool) :=
  weight p (gains s true b) + weight (1-p) (gains s false b)

/-- b = true counts gains in plus, b = false its losses. -/
theorem transition (s : I → Bool) (p : ℝ) (b : Bool) :
    gain s p b =
      p/2 * opposed (number s b) (number s (!b)) +
      (1-p)/2 * unanimous (number s (!b)) (number s b) := by
  rw [gain, forward, reverse]


/-! ## The joint law of the count and the reserve

Charge one unit for a contact. A forward exchange contributes three units,
a reverse exchange removes three. A replacement by the same orientation
still has its full effect on the reserve.
-/

def payment (charged : Bool) : ℤ := if charged then 2 else -4

def payoff (s : I → Bool) (c b : Bool) (t : Draw I) (g : ℤ → ℤ → ℝ) :=
  g ((number (update s c t) b : ℤ) - number s b) (if hit s c t then payment c else -1)

private theorem classify (s : I → Bool) (c b : Bool) (t : Draw I) :
    number (update s c t) b = number s b ↔ ¬hit s c t ∨ s t.1.2.2 = t.2 := by
  rw [show ∀ k n : ℕ, n = k ↔ ¬k < n ∧ ¬n < k by omega, decrease_iff]
  rcases t with ⟨⟨y,z,x⟩,a⟩
  simp only [update, increase, hit]
  exact (show ∀ y z x a c b : Bool,
    ¬(rule y z x a c = b ∧ x = !b) ∧ ¬(rule y z x a c = !b ∧ x = !(!b)) ↔
    ¬accepts y z x a c ∨ x = a by decide) _ _ _ _ _ _

private theorem sample_sum (s : I → Bool) (c b : Bool) (g : ℤ → ℤ → ℝ) :
    (∑ t ∈ samples I, payoff s c b t g) =
    (gains s c b).card * g 1 (payment c) +
    (gains s c (!b)).card * g (-1) (payment c) +
    (steady s c).card * g 0 (payment c) +
    (misses s c).card * g 0 (-1) := by
  have const (S : Finset (Draw I)) (x : ℝ) : (S.card : ℝ) * x = ∑ _t ∈ S, x := by
    rw [sum_const, nsmul_eq_mul]
  simp only [const, gains, steady, misses, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [← decrease_iff s c b t]
  let n := number (update s c t) b
  let k := number s b
  have change (h : n ≠ k) : hit s c t ∧ s t.1.2.2 ≠ t.2 := by
    exact ⟨Classical.byContradiction fun hn => h ((classify s c b t).mpr (.inl hn)),
      fun eq => h ((classify s c b t).mpr (.inr eq))⟩
  rcases steps s c b t with he | he | he
  · by_cases test : hit s c t
    · have eq := ((classify s c b t).mp he).resolve_left (not_not.mpr test)
      simp [payoff, he, test, eq]
    · simp [payoff, he, test]
  · obtain ⟨test,neq⟩ := change (by dsimp [n,k]; omega)
    simp [payoff, he, test, neq]
  · obtain ⟨test,neq⟩ := change (by dsimp [n,k]; omega)
    have less : number (update s c t) b < number s b := by omega
    have diff : (number (update s c t) b : ℤ) - number s b = -1 := by omega
    simp [payoff, diff, test, neq, less, not_lt_of_ge less.le]

def branch (p : ℝ) (s : I → Bool) (c b : Bool) (g : ℤ → ℤ → ℝ) :=
  p * (∑ t ∈ samples I, payoff s c b t g) / (samples I).card

theorem branch_eq (p : ℝ) (s : I → Bool) (c b : Bool) (g : ℤ → ℤ → ℝ) :
    branch p s c b g =
      weight p (gains s c b) * g 1 (payment c) +
      weight p (gains s c (!b)) * g (-1) (payment c) +
      weight p (steady s c) * g 0 (payment c) +
      weight p (misses s c) * g 0 (-1) := by
  rw [branch, sample_sum]
  unfold weight
  ring


/-- Draw uniformly without replacement, toss the fair sign, and mix the
two branches with spent probability e. The test g sees both increments. -/
def observe (e : ℝ) (s : I → Bool) (b : Bool) (g : ℤ → ℤ → ℝ) :=
  branch (1-e) s true b g + branch e s false b g

/-- Seven weights for the same observable. k counts the chosen orientation.
The neutral exchanges are distinct from misses. -/
def forecast (e k l : ℝ) (g : ℤ → ℤ → ℝ) :=
  let fu := (1-e)/2 * opposed k l
  let fd := (1-e)/2 * opposed l k
  let fs := (1-e)/2 * (unanimous k l + unanimous l k)
  let bu := e/2 * unanimous l k
  let bd := e/2 * unanimous k l
  let bs := e/2 * (unanimous k l + unanimous l k)
  let idle := 1 - (fu + fd + fs) - (bu + bd + bs)
  fu * g 1 2 + fd * g (-1) 2 + fs * g 0 2 +
  bu * g 1 (-4) + bd * g (-1) (-4) + bs * g 0 (-4) + idle * g 0 (-1)

/-- Exact joint law from the sampler, for every observable, including
indicators of individual outcomes. No independence of successive draws
is needed for this one-step conditional identity. -/
theorem exact_law (e : ℝ) (s : I → Bool) (b : Bool) (g : ℤ → ℤ → ℝ)
    (n : 3 ≤ Fintype.card I) :
    observe e s b g = forecast e (number s b) (number s (!b)) g := by
  have miss (p : ℝ) (c : Bool) :
      weight p (misses s c) = p -
        (weight p (gains s c b) + weight p (gains s c (!b)) + weight p (steady s c)) :=
    eq_sub_of_add_eq ((add_comm _ _).trans (normalized p s c b n))
  rw [observe, branch_eq, branch_eq, miss, miss]
  simp only [forecast, forward, reverse, neutral _ s _ b, Bool.not_not, payment,
    if_true, Bool.false_eq_true, if_false]
  ring

/-- The positions can differ arbitrarily at a fixed census. -/
theorem same_census (e : ℝ) (s t : I → Bool) (b : Bool) (g : ℤ → ℤ → ℝ)
    (n : 3 ≤ Fintype.card I) (eq : number s b = number t b) :
    observe e s b g = observe e t b g := by
  have other : number s (!b) = number t (!b) := by
    have a := population s b
    have a' := population t b
    omega
  rw [exact_law _ _ _ _ n, exact_law _ t _ _ n, eq, other]

end Distinctions.Observer.Census
