module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Covering a population by actual replacements

A fresh attempt samples an ordered triple of distinct sites, a sign and
a charge. The rest of the transition can depend on the whole state and
the entire outcome. A survivor means the occupant present at launch has
never been replaced. Losing that record is irreversible, even if a later
occupant happens to look the same.

The only probabilistic input about sampling is the mass of each charged
triple and sign conditional on the current state. In particular no
independence between successive populations is assumed.
-/

noncomputable section
namespace Distinctions.Observer.Recruit

open Finset

namespace Sampling

variable {I : Type*}

def sign (b : Bool) : ℝ := if b then 1 else -1

def matchWeight (a b : Bool) : ℝ := if a = b then 1 else 0

theorem same_sign (a b : Bool) : 2 * matchWeight a b = 1 + sign a * sign b := by
  cases a <;> cases b <;> norm_num [matchWeight, sign]

variable [DecidableEq I]

/-- Ordered agreeing pairs sampled without replacement from S. -/
def pairs (S : Finset I) (v : I → Bool) : ℝ :=
  ∑ y ∈ S, ∑ z ∈ S.erase y, matchWeight (v y) (v z)

/-- Removing the diagonal costs one match per peer. The square measures
the gain over a perfectly balanced population. -/
theorem pair_identity (S : Finset I) (v : I → Bool) :
    2 * pairs S v = (S.card : ℝ) * ((S.card : ℝ) - 2) +
      (∑ y ∈ S, sign (v y)) ^ 2 := by
  have row (y : I) (hy : y ∈ S) :
      2 * (∑ z ∈ S.erase y, matchWeight (v y) (v z)) =
        ((S.card : ℝ) - 2) + sign (v y) * (∑ z ∈ S, sign (v z)) := by
    rw [Finset.sum_erase_eq_sub hy, mul_sub, Finset.mul_sum]
    simp only [same_sign, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    rw [show sign (v y) * sign (v y) = 1 by cases v y <;> norm_num [sign]]
    ring
  unfold pairs
  rw [Finset.mul_sum, Finset.sum_congr rfl row, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_mul, pow_two]

variable [Fintype I]

def peers (x : I) : Finset I := univ.erase x

theorem peer_count (x : I) : ((peers x).card : ℝ) = (Fintype.card I : ℝ) - 1 := by
  have card : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [peers, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    Nat.cast_sub card, Nat.cast_one]

theorem peer_floor (v : I → Bool) (x : I) :
    ((Fintype.card I : ℝ) - 1) * ((Fintype.card I : ℝ) - 3) ≤ 2 * pairs (peers x) v := by
  rw [pair_identity, peer_count]
  nlinarith [sq_nonneg (∑ y ∈ peers x, sign (v y))]

/-- Conditional on x, all ordered distinct choices of the two peers have
equal mass. This lower bound is independent of the sign at x. -/
theorem agreement_probability (v : I → Bool) (x : I) (size : 2 < (Fintype.card I : ℝ)) :
    ((Fintype.card I : ℝ) - 3) / (2 * ((Fintype.card I : ℝ) - 2)) ≤
      pairs (peers x) v / (((Fintype.card I : ℝ) - 1) * ((Fintype.card I : ℝ) - 2)) := by
  have h := peer_floor v x
  have h₁ : 0 < (Fintype.card I : ℝ) - 1 := by linarith
  have h₂ : 0 < (Fintype.card I : ℝ) - 2 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h h₂.le]

/-- One charged ordered triple with a specified fresh sign. -/
def atom (N : ℝ) : ℝ := 63 / (128 * N * (N-1) * (N-2))

theorem replacement_floor (v : I → Bool) (x : I) (size : 32 ≤ Fintype.card I) :
    1 / (6 * (Fintype.card I : ℝ)) ≤ pairs (peers x) v * atom (Fintype.card I) := by
  have h : 32 ≤ (Fintype.card I : ℝ) := by exact_mod_cast size
  have N : 0 < (Fintype.card I : ℝ) := by linarith
  have h₁ : 0 < (Fintype.card I : ℝ) - 1 := by linarith
  have h₂ : 0 < (Fintype.card I : ℝ) - 2 := by linarith
  unfold atom
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have c : 128 * ((Fintype.card I : ℝ) - 2) ≤ 189 * ((Fintype.card I : ℝ) - 3) := by linarith
  have bound : 128 * ((Fintype.card I : ℝ) - 1) * ((Fintype.card I : ℝ) - 2) ≤
      378 * pairs (peers x) v := by
    nlinarith only [mul_le_mul_of_nonneg_left c h₁.le, peer_floor v x]
  nlinarith only [mul_le_mul_of_nonneg_left bound N.le]

end Sampling

open Sampling

/-- A charged draw gives the target, the ordered peers and the fresh bit.
All spent outcomes are pooled. -/
abbrev Ticket (I : Type*) := Option (I × I × I × Bool)

variable {I S Ω : Type*} [DecidableEq I] [Fintype I] [Fintype Ω]

/-- The state S may include a complete history. The finite outcomes Ω
may carry other information. Only their aggregate charged masses matter.
The last two fields concern flags for the original occupants. -/
structure Recruitment (I S Ω : Type*) [DecidableEq I] [Fintype I] [Fintype Ω] where
  read : S → I → Bool
  original : S → I → Bool
  weight : S → Ω → ℝ
  paid : S → Ω → Ticket I
  next : S → Ω → S
  nonneg : ∀ s w, 0 ≤ weight s w
  unit : ∀ s, ∑ w, weight s w = 1
  distinct : ∀ s w x y z a, paid s w = some (x,y,z,a) →
    y ∈ peers x ∧ z ∈ (peers x).erase y
  mass : ∀ s x y z a, y ∈ peers x → z ∈ (peers x).erase y →
    (∑ w, if paid s w = some (x,y,z,a) then weight s w else 0) = atom (Fintype.card I)
  lost : ∀ s w x, original s x = false → original (next s w) x = false
  forward : ∀ s w x y z a, paid s w = some (x,y,z,a) → read s y = a → read s z = a →
    original (next s w) x = false

namespace Recruitment

variable (P : Recruitment I S Ω)

def win (v : I → Bool) (x : I) : Ticket I → ℝ
  | none => 0
  | some (i,y,z,a) => if i = x ∧ v y = a ∧ v z = a then 1 else 0

def chance (s : S) (x : I) : ℝ :=
  ∑ w, P.weight s w * win (P.read s) x (P.paid s w)

/-- Decompose a hit into disjoint charged outcomes. -/
theorem by_draw (s : S) (x : I) (w : Ω) :
    P.weight s w * win (P.read s) x (P.paid s w) =
      ∑ y ∈ peers x, ∑ z ∈ (peers x).erase y,
        matchWeight (P.read s y) (P.read s z) *
          (if P.paid s w = some (x,y,z,P.read s y) then P.weight s w else 0) := by
  cases draw : P.paid s w with
  | none => simp [win]
  | some tuple =>
    rcases tuple with ⟨i,j,k,a⟩
    by_cases target : i = x
    · subst i
      obtain ⟨hj,hk⟩ := P.distinct _ _ _ _ _ _ draw
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [Finset.sum_eq_single_of_mem k hk]
        · by_cases same : P.read s j = a
          · simp [win, matchWeight, same, eq_comm]
          · simp [win, same, Ne.symm same]
        · intro z _ ne
          simp [Ne.symm ne]
      · intro y _ ne
        simp [Ne.symm ne]
    · simp [win, target]

theorem chance_formula (s : S) (x : I) :
    P.chance s x = pairs (peers x) (P.read s) * atom (Fintype.card I) := by
  unfold chance pairs
  simp_rw [P.by_draw]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Finset.mul_sum, P.mass s x y z (P.read s y) hy hz]

theorem site_chance (size : 32 ≤ Fintype.card I) (s : S) (x : I) :
    1 / (6 * (Fintype.card I : ℝ)) ≤ P.chance s x := by
  rw [P.chance_formula]
  exact replacement_floor _ _ size

def expect (f : S → ℝ) (s : S) : ℝ := ∑ w, P.weight s w * f (P.next s w)

/-- Expectation over the tree of all future attempts, successful or not. -/
def after : ℕ → (S → ℝ) → S → ℝ
  | 0, f => f
  | t+1, f => P.expect (after t f)

def alive (x : I) (s : S) : ℝ := if P.original s x then 1 else 0

def survivors (s : S) : ℝ := ∑ x, P.alive x s

def missed (s : S) : ℝ := if ∃ x, P.original s x = true then 1 else 0

def covered (s : S) : ℝ := if ∀ x, P.original s x = false then 1 else 0

/-- One minus the uniform lower bound on the replacement probability. -/
def retention (N : ℝ) : ℝ := 1 - 1 / (6 * N)

theorem expect_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (s : S) :
    P.expect f s ≤ P.expect g s := by
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left (h _) (P.nonneg s w)

theorem expect_scale (r : ℝ) (f : S → ℝ) (s : S) :
    P.expect (fun z => r * f z) s = r * P.expect f s := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem after_mono {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (t : ℕ) (s : S) :
    P.after t f s ≤ P.after t g s := by
  induction t generalizing s with
  | zero => exact h s
  | succ t ih => exact P.expect_mono ih s

theorem complement (t : ℕ) (s : S) : P.after t P.covered s = 1 - P.after t P.missed s := by
  induction t generalizing s with
  | zero =>
    simp only [after, covered, missed]
    by_cases h : ∀ x, P.original s x = false
    · simp [h]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨x,hx⟩ := h
      rw [if_pos ⟨x,by simpa using hx⟩, sub_self]
  | succ t ih =>
    simp only [after, expect, ih, mul_sub, mul_one, Finset.sum_sub_distrib, P.unit]

theorem alive_nonneg (x : I) (s : S) : 0 ≤ P.alive x s := by
  unfold alive
  split <;> norm_num

/-- A forward hit kills the original flag. Other outcomes may also kill it. -/
theorem flag_step (s : S) (w : Ω) (x : I) :
    P.alive x (P.next s w) ≤ (1 - win (P.read s) x (P.paid s w)) * P.alive x s := by
  have at_most : P.alive x (P.next s w) ≤ 1 := by unfold alive; split <;> norm_num
  cases old : P.original s x with
  | false => simp [alive, old, P.lost s w x old]
  | true =>
    rw [show P.alive x s = 1 from if_pos old, mul_one]
    cases draw : P.paid s w with
    | none => simpa [win] using at_most
    | some u =>
      rcases u with ⟨i,y,z,a⟩
      rw [win]
      split
      · rename_i h
        obtain ⟨rfl,hy,hz⟩ := h
        simp [alive, P.forward _ _ _ _ _ _ draw hy hz]
      · simpa using at_most

theorem expected_flag (size : 32 ≤ Fintype.card I) (s : S) (x : I) :
    P.expect (P.alive x) s ≤ retention (Fintype.card I) * P.alive x s := by
  calc
    _ ≤ ∑ w, P.weight s w * ((1 - win (P.read s) x (P.paid s w)) * P.alive x s) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (P.flag_step s w x) (P.nonneg s w)
    _ = (1 - P.chance s x) * P.alive x s := by
      simp only [← mul_assoc, ← Finset.sum_mul, mul_sub, mul_one, Finset.sum_sub_distrib, P.unit]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (P.site_chance size s x) 1) (P.alive_nonneg x s)

theorem survivors_step (size : 32 ≤ Fintype.card I) (s : S) :
    P.expect P.survivors s ≤ retention (Fintype.card I) * P.survivors s := by
  simp only [expect, survivors, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ => P.expected_flag size s x

omit [DecidableEq I] in
theorem retention_nonnegative (size : 32 ≤ Fintype.card I) :
    0 ≤ retention (Fintype.card I) := by
  have h : 32 ≤ (Fintype.card I : ℝ) := by exact_mod_cast size
  rw [retention, sub_nonneg, div_le_iff₀ (by linarith)]
  linarith

/-- Conditional contraction at every state iterates over a changing population. -/
theorem repeated {f : S → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (step : ∀ z, P.expect f z ≤ q * f z) (t : ℕ) (s : S) :
    P.after t f s ≤ q ^ t * f s := by
  induction t generalizing s with
  | zero => simp [after]
  | succ t ih =>
    rw [after]
    apply (P.expect_mono (g := fun z => q ^ t * f z) ih s).trans
    rw [P.expect_scale, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (step s) (pow_nonneg hq t)

theorem site_survival (size : 32 ≤ Fintype.card I) (x : I) (t : ℕ) (s : S) :
    P.after t (P.alive x) s ≤ retention (Fintype.card I) ^ t * P.alive x s :=
  P.repeated (retention_nonnegative size) (fun z => P.expected_flag size z x) t s

theorem expected_survivors (size : 32 ≤ Fintype.card I) (t : ℕ) (s : S) :
    P.after t P.survivors s ≤ (Fintype.card I : ℝ) * retention (Fintype.card I) ^ t := by
  have count : P.survivors s ≤ (Fintype.card I : ℝ) := by
    have b : P.survivors s ≤ ∑ _x : I, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      unfold alive
      split <;> norm_num
    simpa using b
  apply (P.repeated (retention_nonnegative size) (P.survivors_step size) t s).trans
  rw [mul_comm (Fintype.card I : ℝ)]
  exact mul_le_mul_of_nonneg_left count (pow_nonneg (retention_nonnegative size) t)

theorem missed_le_survivors (s : S) : P.missed s ≤ P.survivors s := by
  unfold missed
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    rw [← show P.alive x s = 1 from if_pos hx]
    exact Finset.single_le_sum (f := fun i => P.alive i s)
      (fun i _ => P.alive_nonneg i s) (Finset.mem_univ x)
  · exact Finset.sum_nonneg fun i _ => P.alive_nonneg i s

/-- The event of incomplete turnover is bounded by the expected count. -/
theorem coverage (size : 32 ≤ Fintype.card I) (t : ℕ) (s : S) :
    1 - (Fintype.card I : ℝ) * (1 - 1 / (6 * (Fintype.card I : ℝ))) ^ t ≤
      P.after t P.covered s := by
  rw [P.complement]
  exact sub_le_sub_left ((P.after_mono P.missed_le_survivors t s).trans
    (P.expected_survivors size t s)) 1

/-- A confidence target δ gives an explicit sufficient number of attempts.
The logarithm is natural. No rounding convention is needed. -/
theorem turnover_by (size : 32 ≤ Fintype.card I) (t : ℕ) (s : S)
    (δ : ℝ) (pos : 0 < δ)
    (time : 6 * (Fintype.card I : ℝ) * Real.log ((Fintype.card I : ℝ) / δ) ≤ t) :
    1 - δ ≤ P.after t P.covered s := by
  refine le_trans ?_ (P.coverage size t s)
  apply sub_le_sub_left
  let N : ℝ := Fintype.card I
  have count : 32 ≤ N := by unfold N; exact_mod_cast size
  have hp : 0 < N := by linarith
  have six : 0 < 6 * N := by positivity
  have deadline : Real.log (N / δ) ≤ (t : ℝ) / (6 * N) := by
    rw [le_div_iff₀ six, mul_comm]
    exact time
  have linear : 1 - 1 / (6*N) ≤ Real.exp (-(1 / (6*N))) := by
    linarith [Real.add_one_le_exp (-(1 / (6*N)))]
  calc
    _ ≤ N * Real.exp (-(1 / (6*N))) ^ t :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (retention_nonnegative size) linear t) hp.le
    _ ≤ N * Real.exp (-Real.log (N / δ)) := by
      rw [← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ hp.le
      rw [Real.exp_le_exp, mul_neg, ← mul_div_assoc, mul_one]
      exact neg_le_neg deadline
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp

end Recruitment

/-! A concrete mixed-population kernel. All tuples are admitted as finite
outcomes. Repeated sites have weight zero. -/
namespace MixedSites

abbrev Trial (I : Type*) := I × I × I × Bool × Bool

def denominator (n : ℝ) := 128 * n * (n-1) * (n-2)

def price (w : Trial I) : ℝ :=
  if w.2.1 ∈ peers w.1 then
    if w.2.2.1 ∈ (peers w.1).erase w.2.1 then
      (if w.2.2.2.2 then 63 else 1) / denominator (Fintype.card I)
    else 0
  else 0

def view (w : Trial I) : Ticket I :=
  if w.2.2.2.2 = true ∧ w.2.1 ∈ peers w.1 ∧ w.2.2.1 ∈ (peers w.1).erase w.2.1 then
    some (w.1,w.2.1,w.2.2.1,w.2.2.2.1)
  else none

theorem ticket_iff (w : Trial I) (x y z : I) (a : Bool) :
    view w = some (x,y,z,a) ↔ w = (x,y,z,a,true) ∧ y ∈ peers x ∧ z ∈ (peers x).erase y := by
  rcases w with ⟨i,j,k,b,c⟩
  unfold view
  simp only
  split
  · rename_i h
    constructor
    · intro e
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact ⟨by rw [h.1],h.2⟩
    · rintro ⟨e,_⟩
      cases e
      rfl
  · rename_i h
    constructor
    · simp
    · rintro ⟨e,yz⟩
      cases e
      exact (h ⟨rfl,yz⟩).elim

theorem price_nonnegative (size : 32 ≤ Fintype.card I) (w : Trial I) : 0 ≤ price w := by
  have h : 32 ≤ (Fintype.card I : ℝ) := by exact_mod_cast size
  have h₁ : 0 < (Fintype.card I : ℝ) - 1 := by linarith
  have h₂ : 0 < (Fintype.card I : ℝ) - 2 := by linarith
  unfold price denominator
  split
  · split
    · split <;> positivity
    · exact le_rfl
  · exact le_rfl

theorem ticket_mass (x y z : I) (a : Bool) (hy : y ∈ peers x) (hz : z ∈ (peers x).erase y) :
    (∑ w : Trial I, if view w = some (x,y,z,a) then price w else 0) = atom (Fintype.card I) := by
  simp only [ticket_iff, hy, hz, and_true]
  rw [Finset.sum_ite_eq' univ (x,y,z,a,true), if_pos (mem_univ _)]
  simp [price, hy, hz, denominator, atom]

theorem price_total (size : 32 ≤ Fintype.card I) :
    ∑ w : Trial I, price w = 1 := by
  let N : ℝ := Fintype.card I
  have h : 32 ≤ N := by unfold N; exact_mod_cast size
  have hp : 0 < N := by linarith
  have h₁ : 0 < N - 1 := by linarith
  have h₂ : 0 < N - 2 := by linarith
  have trip (x y z : I) :
      ∑ a : Bool, ∑ b : Bool, price (x,y,z,a,b) =
        if y ∈ peers x then if z ∈ (peers x).erase y then 1 / (N * (N-1) * (N-2)) else 0
          else 0 := by
    simp only [Fintype.sum_bool, price, Bool.false_eq_true, if_true, if_false]
    split
    · split
      · change 63 / denominator N + 1 / denominator N +
          (63 / denominator N + 1 / denominator N) = _
        unfold denominator
        field_simp
        ring
      · norm_num
    · norm_num
  have row (x y : I) :
      ∑ z : I, ∑ a : Bool, ∑ b : Bool, price (x,y,z,a,b) =
        if y ∈ peers x then 1 / (N * (N-1)) else 0 := by
    simp_rw [trip]
    by_cases hy : y ∈ peers x
    · simp only [if_pos hy]
      rw [← Finset.sum_filter,
        show univ.filter (fun z => z ∈ (peers x).erase y) = (peers x).erase y by ext; simp,
        Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hy,
        Nat.cast_sub (Finset.card_pos.mpr ⟨y,hy⟩), peer_count, Nat.cast_one]
      change (N - 1 - 1) * (1 / (N * (N-1) * (N-2))) = _
      field_simp
      ring
    · simp [hy]
  have site (x : I) :
      ∑ y : I, ∑ z : I, ∑ a : Bool, ∑ b : Bool, price (x,y,z,a,b) = 1/N := by
    simp_rw [row]
    rw [← Finset.sum_filter, show univ.filter (fun y => y ∈ peers x) = peers x by ext; simp,
      Finset.sum_const, nsmul_eq_mul, peer_count]
    change (N-1) * (1/(N*(N-1))) = _
    field_simp
    ring
  simp only [Trial, Fintype.sum_prod_type, site, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change N * (1/N) = _
  field_simp

/-- The signs and the flags recording which launch occupants remain. -/
abbrev Population (I : Type*) := (I → Bool) × (I → Bool)

def change (s : Population I) (w : Trial I) : Population I :=
  let probe := if w.2.2.2.2 then w.2.2.2.1 else s.1 w.1
  if s.1 w.2.1 = probe ∧ s.1 w.2.2.1 = probe then
    (Function.update s.1 w.1 w.2.2.2.1, Function.update s.2 w.1 false)
  else s

/-- A successful spent encounter replaces the occupant too, even though
the lower bound uses only the charged branch. -/
def process (I : Type*) [DecidableEq I] [Fintype I] (size : 32 ≤ Fintype.card I) :
    Recruitment I (Population I) (Trial I) where
  read := Prod.fst
  original := Prod.snd
  weight _ := price
  paid _ := view
  next := change
  nonneg _ := price_nonnegative size
  unit _ := price_total size
  distinct _ w x y z a h := ((ticket_iff w x y z a).mp h).2
  mass _ := ticket_mass
  lost s w x old := by
    simp only [change]
    split_ifs <;> simp [Function.update_apply, old]
  forward s w x y z a paid hy hz := by
    obtain ⟨rfl,_⟩ := (ticket_iff w x y z a).mp paid
    simp [change, hy, hz]

theorem all_replaced (size : 32 ≤ Fintype.card I) (v : I → Bool)
    (t : ℕ) (δ : ℝ) (pos : 0 < δ)
    (time : 6 * (Fintype.card I : ℝ) * Real.log ((Fintype.card I : ℝ) / δ) ≤ t) :
    1 - δ ≤ (process I size).after t (process I size).covered (v, fun _ => true) :=
  (process I size).turnover_by size t _ δ pos time

end MixedSites
end Distinctions.Observer.Recruit
end
