module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite obstruction to a perfect one-bit bath

A bath word is a string of four possible names. A common renaming acts on
every slot by the same permutation. The success set for all data inputs
is invariant under that action when both the implemented and desired maps
respect renaming. No invariance of the prepared distribution is needed.

The counting proof chooses a distinguished slot and, when possible, another
slot carrying a different name. There are twelve ordered pairs of distinct
names. Their fibers in an invariant set have equal size. The four diagonal
fibers each contain at most one constant word.

The last theorem proves a strict preparation deficit of more than one bit
at zero error. The asymptotic construction is a separate question.
-/

namespace Formation.Bath
open Finset

abbrev Name4 := Fin 4
abbrev Word (n : ℕ) := Fin n → Name4

variable {n : ℕ}

/-- Membership is preserved under every simultaneous renaming. -/
def Invariant (S : Finset (Word n)) : Prop :=
  ∀ (σ : Equiv.Perm Name4) (w : Word n), w ∈ S → σ ∘ w ∈ S

/-- This choice depends only on the set of eligible slots. -/
private noncomputable def pick (i : Fin n) (p : Fin n → Prop) : Fin n := by
  classical
  exact if h : ∃ j, p j then h.choose else i

private theorem pick_spec (i : Fin n) (p : Fin n → Prop) (h : ∃ j, p j) :
    p (pick i p) := by
  rw [pick, dite_eq_left h]
  exact h.choose_spec

private noncomputable def marks (i : Fin n) (w : Word n) : Name4 × Name4 :=
  (w i, w (pick i fun j => w j ≠ w i))

private theorem marks_rename (i : Fin n) (σ : Equiv.Perm Name4) (w : Word n) :
    marks i (σ ∘ w) = (σ (marks i w).1, σ (marks i w).2) := by
  have e : (fun j => (σ ∘ w) j ≠ (σ ∘ w) i) = (fun j => w j ≠ w i) := by
    funext j
    simp
  unfold marks
  rw [e]
  rfl

private theorem marks_diagonal (i : Fin n) (a : Name4) (w : Word n)
    (h : marks i w = (a,a)) : w = fun _ => a := by
  have h₁ : w i = a := congrArg Prod.fst h
  have h₂ : w (pick i fun j => w j ≠ w i) = a := congrArg Prod.snd h
  funext j
  rw [← h₁]
  by_contra ne
  exact pick_spec i (fun k => w k ≠ w i) ⟨j, ne⟩ (h₂.trans h₁.symm)

private theorem fiber_eq {S : Finset (Word n)} (h : Invariant S) (i : Fin n)
    (σ : Equiv.Perm Name4) (a b : Name4) :
    (S.filter fun w => marks i w = (a,b)).card =
      (S.filter fun w => marks i w = (σ a, σ b)).card := by
  apply card_bij' (fun w _ => σ ∘ w) (fun w _ => σ.symm ∘ w)
  · intro w hw
    obtain ⟨hs, hm⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨h σ w hs, by rw [marks_rename, hm]⟩
  · intro w hw
    obtain ⟨hs, hm⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨h σ.symm w hs, by simp [marks_rename, hm]⟩
  · intro w _
    funext j
    simp
  · intro w _
    funext j
    simp

private theorem move_pair (a b : Name4) (h : a ≠ b) :
    ∃ σ : Equiv.Perm Name4, σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap (0 : Name4) a
  have h₀ : τ 0 = a := Equiv.swap_apply_left _ _
  have h₁ : a ≠ τ 1 := by
    rw [← h₀]
    exact τ.injective.ne (by decide)
  refine ⟨τ.trans (Equiv.swap (τ 1) b), ?_, ?_⟩
  · change Equiv.swap (τ 1) b (τ 0) = a
    rw [h₀, Equiv.swap_apply_of_ne_of_ne h₁ h]
  · exact Equiv.swap_apply_left _ _

/-- The four diagonal fibers have size 0 or 1 and the twelve other fibers
all have the same size. This holds already for a single slot. -/
theorem invariant_count {S : Finset (Word n)} (hn : 1 ≤ n) (h : Invariant S) :
    ∃ d k : ℕ, d ≤ 1 ∧ S.card = 4 * d + 12 * k := by
  let i : Fin n := ⟨0, hn⟩
  let f := fun p : Name4 × Name4 => (S.filter fun w => marks i w = p).card
  have eq (p : Name4 × Name4) : f p = if p.1 = p.2 then f (0,0) else f (0,1) := by
    obtain ⟨a,b⟩ := p
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left rfl]
      have hc := fiber_eq h i (Equiv.swap 0 a) 0 0
      rw [Equiv.swap_apply_left] at hc
      exact hc.symm
    · rw [ite_eq_right hab]
      obtain ⟨σ,h₀,h₁⟩ := move_pair a b hab
      have hc := fiber_eq h i σ 0 1
      rw [h₀,h₁] at hc
      exact hc.symm
  refine ⟨f (0,0), f (0,1), ?_, ?_⟩
  · apply card_le_one.mpr
    intro u hu v hv
    exact (marks_diagonal i 0 u (mem_filter.mp hu).2).trans
      (marks_diagonal i 0 v (mem_filter.mp hv).2).symm
  · have diag : (univ.filter fun p : Name4 × Name4 => p.1 = p.2).card = 4 := by decide
    have off : (univ.filter fun p : Name4 × Name4 => ¬p.1 = p.2).card = 12 := by decide
    calc
      S.card = ∑ p : Name4 × Name4, f p :=
        card_eq_sum_card_fiberwise (f := marks i) (t := univ) (fun _ _ => mem_univ _)
      _ = ∑ p : Name4 × Name4, if p.1 = p.2 then f (0,0) else f (0,1) :=
        sum_congr rfl (fun p _ => eq p)
      _ = _ := by
        rw [sum_ite, sum_const, sum_const, diag, off, smul_eq_mul, smul_eq_mul]

theorem invariant_mod12 {S : Finset (Word n)} (hn : 1 ≤ n) (h : Invariant S) :
    S.card % 12 = 0 ∨ S.card % 12 = 4 := by
  obtain ⟨d,k,hd,hc⟩ := invariant_count hn h
  omega

private theorem half_mod12 (hn : 2 ≤ n) : (4^n / 2 : ℕ) % 12 = 8 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have even : 4^n % 2 = 0 := by
      cases n with
      | zero => omega
      | succ k => rw [pow_succ]; omega
    rw [pow_succ]
    omega

theorem no_exact_half {S : Finset (Word n)} (hn : 2 ≤ n) (h : Invariant S) :
    S.card ≠ 4^n / 2 := by
  have := invariant_mod12 (S := S) (by omega) h
  have := half_mod12 hn
  omega

theorem four_word_gap {S : Finset (Word n)} (hn : 2 ≤ n) (h : Invariant S)
    (le : 2 * S.card ≤ 4^n) : S.card + 4 ≤ 4^n / 2 := by
  have := invariant_mod12 (S := S) (by omega) h
  have := half_mod12 hn
  omega

section Capacity
variable {D : Type*} [DecidableEq D]

/-- For a given input, which bath words yield the requested data output? -/
def success (F : D × Word n → D × Word n) (G : D → D) (x : D) : Finset (Word n) :=
  univ.filter fun w => (F (x,w)).1 = G x

/-- If two target outputs coincide, their successful inputs fit injectively
into a single copy of the bath. The two success sets may overlap. -/
theorem merge_capacity (F : D × Word n → D × Word n) (G : D → D)
    (inj : Function.Injective F) (x y : D) (ne : x ≠ y) (merge : G x = G y) :
    (success F G x).card + (success F G y).card ≤ 4^n := by
  let encode : (↥(success F G x) ⊕ ↥(success F G y)) → D × Word n :=
    Sum.elim (fun w => (x,w.val)) (fun w => (y,w.val))
  have enc : Function.Injective encode := by
    intro a b eq
    cases a <;> cases b <;> simp [encode, ne, Ne.symm ne] at eq ⊢ <;> assumption
  have output (a) : (F (encode a)).1 = G y := by
    cases a with
    | inl w => exact (mem_filter.mp w.property).2.trans merge
    | inr w => exact (mem_filter.mp w.property).2
  have packing := Fintype.card_le_of_injective (fun a => (F (encode a)).2)
    (fun a b eq => enc (inj (Prod.ext ((output a).trans (output b).symm) eq)))
  simpa [Word, Name4, Fintype.card_pi_const] using packing

variable [Fintype D]

/-- A single bath word must work for every data input at zero error. -/
def good (F : D × Word n → D × Word n) (G : D → D) : Finset (Word n) :=
  univ.filter fun w => ∀ x, (F (x,w)).1 = G x

theorem good_capacity (F : D × Word n → D × Word n) (G : D → D)
    (inj : Function.Injective F) (x y : D) (ne : x ≠ y) (merge : G x = G y) :
    2 * (good F G).card ≤ 4^n := by
  have sub (z) : good F G ⊆ success F G z :=
    fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2 z⟩
  rw [Nat.two_mul]
  exact (Nat.add_le_add (card_le_card (sub x)) (card_le_card (sub y))).trans
    (merge_capacity F G inj x y ne merge)

end Capacity

/-- Three active names and a witness which must be returned unchanged. -/
abbrev Data4 := Name4 × Name4 × Name4 × Name4

def renameData (σ : Equiv.Perm Name4) (x : Data4) : Data4 :=
  (σ x.1, σ x.2.1, σ x.2.2.1, σ x.2.2.2)

/-- The guarded exchange in the ruler construction, with the witness retained. -/
def guardedWrite (x : Data4) : Data4 :=
  let (a,b,c,d) := x
  if a ≠ b ∧ c = d then
    if a = c then (b,a,b,d) else if b = c then (b,a,a,d) else x
  else x

theorem guarded_rename (σ : Equiv.Perm Name4) (x : Data4) :
    guardedWrite (renameData σ x) = renameData σ (guardedWrite x) := by
  obtain ⟨a,b,c,d⟩ := x
  simp only [renameData, guardedWrite, ne_eq, σ.injective.eq_iff]
  split_ifs <;> rfl

/-- Only the data output needs to commute with simultaneous renaming. -/
def EquivariantData (F : Data4 × Word n → Data4 × Word n) : Prop :=
  ∀ (σ : Equiv.Perm Name4) (x : Data4) (w : Word n),
    (F (renameData σ x, σ ∘ w)).1 = renameData σ (F (x,w)).1

theorem guarded_invariant (F : Data4 × Word n → Data4 × Word n)
    (eqv : EquivariantData F) : Invariant (good F guardedWrite) := by
  intro σ w hw
  refine mem_filter.mpr ⟨mem_univ _, fun x => ?_⟩
  have rev : renameData σ (renameData σ.symm x) = x := by simp [renameData]
  calc
    (F (x, σ ∘ w)).1 = renameData σ (F (renameData σ.symm x,w)).1 := by
      simpa only [rev] using eqv σ (renameData σ.symm x) w
    _ = renameData σ (guardedWrite (renameData σ.symm x)) := by
      rw [(mem_filter.mp hw).2]
    _ = guardedWrite x := by rw [← guarded_rename, rev]

theorem guarded_capacity (F : Data4 × Word n → Data4 × Word n)
    (inj : Function.Injective F) : 2 * (good F guardedWrite).card ≤ 4^n :=
  good_capacity F guardedWrite inj (0,1,0,0) (1,0,1,0) (by decide) (by decide)

/-- Every element of the prepared support must work for every input.
The support itself may break the renaming symmetry. -/
def ExactOn (F : Data4 × Word n → Data4 × Word n) (S : Finset (Word n)) : Prop :=
  ∀ w ∈ S, ∀ x, (F (x,w)).1 = guardedWrite x

theorem support_subset {F : Data4 × Word n → Data4 × Word n} {S : Finset (Word n)}
    (ok : ExactOn F S) : S ⊆ good F guardedWrite :=
  fun w hw => mem_filter.mpr ⟨mem_univ _, ok w hw⟩

/-- The loss of at least four bath words applies to every zero-error support. -/
theorem guarded_support_gap {F : Data4 × Word n → Data4 × Word n} {S : Finset (Word n)}
    (hn : 2 ≤ n) (inj : Function.Injective F) (eqv : EquivariantData F)
    (ok : ExactOn F S) : S.card + 4 ≤ 4^n / 2 :=
  (Nat.add_le_add_right (card_le_card (support_subset ok)) 4).trans
    (four_word_gap hn (guarded_invariant F eqv) (guarded_capacity F inj))

/-- No finite bath of any size can reach one half of the uniform space. -/
theorem guarded_strict {F : Data4 × Word n → Data4 × Word n} {S : Finset (Word n)}
    (inj : Function.Injective F) (eqv : EquivariantData F) (ok : ExactOn F S) :
    2 * S.card < 4^n := by
  by_cases hn : 2 ≤ n
  · have := guarded_support_gap hn inj eqv ok
    omega
  have hs := card_le_card (support_subset ok)
  have hc := guarded_capacity F inj
  have cases_n : n = 0 ∨ n = 1 := by omega
  rcases cases_n with rfl | rfl
  · simp only [pow_zero] at hc ⊢
    omega
  · have hm := invariant_mod12 (n := 1) (by decide) (guarded_invariant F eqv)
    simp only [pow_one] at hc ⊢
    omega

open Real

/-- Shannon entropy in bits, summed over the positive support. -/
noncomputable def entropyBits {α : Type*} (S : Finset α) (p : α → ℝ) : ℝ :=
  -(∑ w ∈ S, p w * log (p w)) / log 2

/-- Every finite, input-independent, zero-error preparation for this
guarded write has deficit strictly greater than one bit. The distribution
is specified by its positive masses on S. Values outside S are ignored. -/
theorem guarded_deficit {n : ℕ} {F : Data4 × Word n → Data4 × Word n} {S : Finset (Word n)}
    (injective : Function.Injective F) (equivariant : EquivariantData F) (exactOn : ExactOn F S)
    (p : Word n → ℝ) (positive : ∀ w ∈ S, 0 < p w) (normalized : ∑ w ∈ S, p w = 1) :
    1 < 2 * (n : ℝ) - entropyBits S p := by
  -- Twice the uniform bath weight has total mass strictly below one on S.
  let u := 2 / (4:ℝ)^n
  have hu : 0 < u := by unfold u; positivity
  have small : (S.card : ℝ) * u < 1 := by
    rw [show u = 2 / (4:ℝ)^n from rfl, ← mul_div_assoc, div_lt_one (by positivity), mul_comm]
    exact_mod_cast guarded_strict injective equivariant exactOn
  -- Sum p log(u/p) ≤ u − p over S, then convert the logarithms to bits.
  have point (w) (hw : w ∈ S) : p w * log u - p w * log (p w) ≤ u - p w := by
    have h := positive w hw
    have bound := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu h)) h.le
    rwa [log_div hu.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at bound
  have s := sum_le_sum point
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, normalized, one_mul, sum_const,
    nsmul_eq_mul] at s
  have lu : log u = log 2 - (n : ℝ) * (2 * log 2) := by
    have e : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]
    rw [show u = 2 / (4:ℝ)^n from rfl, log_div (by positivity) (by positivity), log_pow, e]
  rw [lu] at s
  unfold entropyBits
  rw [lt_sub_comm, div_lt_iff₀ (log_pos (by norm_num))]
  linarith

end Formation.Bath

#print axioms Formation.Bath.invariant_mod12
#print axioms Formation.Bath.merge_capacity
#print axioms Formation.Bath.guarded_support_gap
#print axioms Formation.Bath.guarded_deficit
