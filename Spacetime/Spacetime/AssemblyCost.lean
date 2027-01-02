module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Gravity XVIII, §§11 and 13 — the cost of assembly

Work after the first port has become one alternating cycle. On each side, index the
remaining requests and remaining owners in their respective orders around the cut.
A permutation sends each requested endpoint to its present owner. Moving the owner
of request zero to the front costs its index in adjacent slides. Deleting the
settled position leaves the other owners in their original relative order.

We prove an exact reversible code in these coordinates, the sharp slide bound and
a lower bound even for a pooled archive with a choice of stopping times. Separately,
we prove the reserve bound for reversible dynamics on an ambient geometry space.
The latter takes the input count and the set of goal geometries as parameters.
No cycle-splicing, geometric growth or lattice enumeration is assumed by the code.
-/

@[expose] public section

namespace Distinctions.AssemblyCost

open Equiv Finset

noncomputable section

/-- Isolate the owner of request zero, retaining the order on the remaining positions. -/
def peel : (n : ℕ) → Perm (Fin (n + 1)) ≃ Fin (n + 1) × Perm (Fin n)
  | 0 => Perm.decomposeFin
  | _ + 1 => Perm.decomposeFin'

theorem peel_zero {n : ℕ} (p : Perm (Fin (n + 1))) :
    (peel n p).1 = p 0 := by
  obtain ⟨⟨i, q⟩, rfl⟩ := (peel n).symm.surjective p
  rw [Equiv.apply_symm_apply]
  cases n <;> simp [peel]

/-- The inverse inserts the removed owner at exactly the recorded position. -/
theorem peel_succ {n : ℕ} (p : Perm (Fin (n + 1))) (j : Fin n) :
    p j.succ = (p 0).succAbove ((peel n p).2 j) := by
  obtain ⟨⟨i, q⟩, rfl⟩ := (peel n).symm.surjective p
  rw [Equiv.apply_symm_apply]
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => simp [peel]

/-- In the original coordinates, the slide shifts owners before the selected
position one place to the right and leaves all later positions unchanged. -/
theorem owner_after_slide {n : ℕ} (p : Perm (Fin (n + 1))) (j : Fin n) :
    ((peel n p).2 j).val + 1 =
      if p j.succ < p 0 then (p j.succ).val + 1 else (p j.succ).val := by
  rw [peel_succ]
  by_cases h : ((peel n p).2 j).castSucc < p 0
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    have hn : ¬ ((peel n p).2 j).succ < p 0 :=
      not_lt.mpr ((le_of_not_gt h).trans Fin.castSucc_lt_succ.le)
    rw [ite_eq_right hn]
    rfl

/-- One digit per request, of radices n, n−1, ..., 1 in time order. -/
def Digits : ℕ → Type
  | 0 => Unit
  | n + 1 => Fin (n + 1) × Digits n

/-- Encode by removing the current owner, decode by ordered insertion. -/
def writeLog : (n : ℕ) → Perm (Fin n) ≃ Digits n
  | 0 => Equiv.equivPUnit _
  | n + 1 => (peel n).trans (Equiv.prodCongr (Equiv.refl _) (writeLog n))

theorem writeLog_step {n : ℕ} (p : Perm (Fin (n + 1))) :
    writeLog (n + 1) p = (p 0, writeLog n (peel n p).2) := by
  rw [← peel_zero]
  rfl

def slides : (n : ℕ) → Digits n → ℕ
  | 0, _ => 0
  | n + 1, l => l.1.val + slides n l.2

/-- Twice the triangular bound, to avoid truncated division. -/
theorem slides_le (n : ℕ) (l : Digits n) : 2 * slides n l + n ≤ n ^ 2 := by
  induction n with
  | zero => simp [slides]
  | succ n ih =>
    have h := ih l.2
    have hi := l.1.isLt
    rw [slides, show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
    omega

/-- Selecting the final remaining owner at every stage attains the bound. -/
def lastLog : (n : ℕ) → Digits n
  | 0 => ()
  | n + 1 => (Fin.last n, lastLog n)

theorem lastLog_slides (n : ℕ) : 2 * slides n (lastLog n) + n = n ^ 2 := by
  induction n with
  | zero => simp [slides]
  | succ n ih =>
    simp only [lastLog, slides, Fin.val_last]
    rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
    omega

/-- Exactly k swaps of neighboring owner positions. -/
inductive SwapRun {n : ℕ} : ℕ → Perm (Fin n) → Perm (Fin n) → Prop
  | refl (p) : SwapRun 0 p p
  | step {k p q} (a b : Fin n) (adj : a.val + 1 = b.val)
      (tail : SwapRun k (p.trans (swap a b)) q) : SwapRun (k + 1) p q

variable {n : ℕ}

theorem SwapRun.append {k l : ℕ} {p q r : Perm (Fin n)}
    (h : SwapRun k p q) (g : SwapRun l q r) : SwapRun (k + l) p r := by
  induction h with
  | refl => simpa using g
  | step a b adj _ ih =>
    rw [Nat.succ_add]
    exact .step a b adj (ih g)

/-- Insert the first request with owner i before the remaining requests. -/
def put (i : Fin (n + 1)) (q : Perm (Fin n)) := (peel n).symm (i, q)

@[simp] theorem put_zero (i : Fin (n + 1)) (q : Perm (Fin n)) :
    put i q 0 = i := by
  rw [← peel_zero, put, Equiv.apply_symm_apply]

@[simp] theorem put_succ (i : Fin (n + 1)) (q : Perm (Fin n)) (j : Fin n) :
    put i q j.succ = i.succAbove (q j) := by
  rw [peel_succ, put_zero, put, Equiv.apply_symm_apply]

theorem put_swap (i : Fin n) (q : Perm (Fin n)) :
    (put i.succ q).trans (swap i.castSucc i.succ) = put i.castSucc q := by
  ext x : 1
  induction x using Fin.cases with
  | zero => simp
  | succ j =>
    rw [Equiv.trans_apply, put_succ, put_succ]
    rcases lt_trichotomy (q j) i with h | h | h
    · rw [Fin.succAbove_succ_of_le _ _ h.le, Fin.succAbove_castSucc_of_lt _ _ h]
      have hl := Fin.castSucc_lt_castSucc_iff.mpr h
      exact swap_apply_of_ne_of_ne hl.ne (hl.trans Fin.castSucc_lt_succ).ne
    · simp [h]
    · rw [Fin.succAbove_succ_of_lt _ _ h, Fin.succAbove_castSucc_of_le _ _ h.le]
      have hg := Fin.succ_lt_succ_iff.mpr h
      exact swap_apply_of_ne_of_ne (Fin.castSucc_lt_succ.trans hg).ne' hg.ne'

theorem slide_to_front (i : Fin (n + 1)) (q : Perm (Fin n)) :
    SwapRun i.val (put i q) (put 0 q) := by
  induction i using Fin.induction with
  | zero => exact .refl _
  | succ i ih =>
    refine .step i.castSucc i.succ rfl ?_
    rw [put_swap]
    exact ih

theorem put_shift_swap (a b : Fin n) (p : Perm (Fin n)) :
    (put 0 p).trans (swap a.succ b.succ) = put 0 (p.trans (swap a b)) := by
  ext x : 1
  induction x using Fin.cases with
  | zero => simp [swap_apply_def, Ne.symm (Fin.succ_ne_zero a), Ne.symm (Fin.succ_ne_zero b)]
  | succ j =>
    by_cases ha : p j = a
    · simp [ha]
    by_cases hb : p j = b
    · simp [hb]
    simp [swap_apply_def, ha, hb]

theorem SwapRun.protect {k : ℕ} {p q : Perm (Fin n)} (h : SwapRun k p q) :
    SwapRun k (put 0 p) (put 0 q) := by
  induction h with
  | refl => exact .refl _
  | step a b adj _ ih =>
    refine .step a.succ b.succ (congrArg Nat.succ adj) ?_
    rw [put_shift_swap]
    exact ih

@[simp] theorem put_id (n : ℕ) : put 0 (Equiv.refl (Fin n)) = Equiv.refl _ := by
  ext x : 1
  induction x using Fin.cases <;> simp

/-- An actual run of the counted length settles every requested endpoint.
The induction protects the settled prefix from subsequent swaps. -/
theorem writeLog_run (n : ℕ) (p : Perm (Fin n)) :
    SwapRun (slides n (writeLog n p)) p (Equiv.refl _) := by
  induction n with
  | zero =>
    have h : p = Equiv.refl _ := Subsingleton.elim _ _
    rw [h]
    exact .refl _
  | succ n ih =>
    obtain ⟨⟨i, q⟩, rfl⟩ := (peel n).symm.surjective p
    rw [writeLog_step, Equiv.apply_symm_apply]
    change SwapRun ((put i q 0).val + slides n (writeLog n q)) (put i q) _
    rw [put_zero]
    have h := (ih q).protect
    rw [put_id] at h
    exact (slide_to_front i q).append h

/-- There are h = n+1 owners per side. Request zero on the seed side is the
retained endpoint, already owned by source zero. -/
abbrev SeedOwners (n : ℕ) := {p : Perm (Fin (n + 1)) // p 0 = 0}

def dropSeed (n : ℕ) : SeedOwners n ≃ Perm (Fin n) where
  toFun p := (peel n p.val).2
  invFun q := ⟨put 0 q, put_zero _ _⟩
  left_inv p := by
    apply Subtype.ext
    change (peel n).symm (0, (peel n p.val).2) = p.val
    have h : (peel n p.val).1 = 0 := (peel_zero p.val).trans p.property
    refine (congrArg (fun i => (peel n).symm (i, (peel n p.val).2)) h.symm).trans ?_
    exact Equiv.symm_apply_apply _ _
  right_inv q := by
    simp [put]

/-- Odd sources, then even sources (including the seed). -/
abbrev Port (n : ℕ) := Perm (Fin (n + 1)) × SeedOwners n

abbrev PortLog (n : ℕ) := Digits (n + 1) × Digits n

def portCode (n : ℕ) : Port n ≃ PortLog n :=
  Equiv.prodCongr (writeLog (n + 1)) ((dropSeed n).trans (writeLog n))

def work (l : PortLog n) : ℕ := slides (n + 1) l.1 + slides n l.2

/-- Both sides reach the prescribed order, preserving the seed, using the two
lists of digits. The two orders may be interleaved since the sources are disjoint. -/
theorem port_run (p : Port n) :
    SwapRun (slides (n + 1) (portCode n p).1) p.1 (Equiv.refl _) ∧
    SwapRun (slides n (portCode n p).2) p.2.val (Equiv.refl _) := by
  refine ⟨writeLog_run _ _, ?_⟩
  have h := (writeLog_run n (dropSeed n p.2)).protect
  rw [put_id] at h
  have hs : put 0 (dropSeed n p.2) = p.2.val :=
    congrArg Subtype.val ((dropSeed n).symm_apply_apply p.2)
  rw [hs] at h
  exact h

theorem work_le (l : PortLog n) : work l ≤ n ^ 2 := by
  have h := slides_le (n + 1) l.1
  have g := slides_le n l.2
  rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring] at h
  unfold work
  omega

/-- Sharp for the ordered procedure, including h = 1. -/
theorem work_attained (n : ℕ) : ∃ p : Port n, work (portCode n p) = n ^ 2 := by
  refine ⟨(portCode n).symm (lastLog (n + 1), lastLog n), ?_⟩
  rw [Equiv.apply_symm_apply]
  have h := lastLog_slides (n + 1)
  have g := lastLog_slides n
  rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring] at h
  change slides (n + 1) (lastLog (n + 1)) + slides n (lastLog n) = n ^ 2
  omega

theorem two_port_work (n : ℕ) :
    IsGreatest (Set.range (fun p : Port n × Port n =>
      work (portCode n p.1) + work (portCode n p.2))) (2 * n ^ 2) := by
  obtain ⟨p, hp⟩ := work_attained n
  refine ⟨⟨(p,p), by simp [hp, two_mul]⟩, ?_⟩
  rintro _ ⟨⟨q,r⟩, rfl⟩
  rw [two_mul]
  exact Nat.add_le_add (work_le _) (work_le _)

/-- Exact size of the input fibre over the retained seed pair and the fixed cycle. -/
theorem fibre_size (n : ℕ) :
    Fintype.card (Port n × Port n) = ((n+1).factorial * n.factorial) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_congr (dropSeed n)]
  simp [Fintype.card_perm, pow_two]

/-- Every pair of digit lists is used, including the lists with maximal digits. -/
theorem archive_size (n : ℕ) :
    Nat.card (PortLog n × PortLog n) = ((n+1).factorial * n.factorial) ^ 2 := by
  rw [← Nat.card_congr (Equiv.prodCongr (portCode n) (portCode n)),
    Nat.card_eq_fintype_card, fibre_size]

/-- Once cycle and seed pair are fixed, any lossless pooled record, even read
at a variable time, pays the full fibre size across time and archive together. -/
theorem pooled_archive {T A : Type*} [Fintype T] [Fintype A]
    (save : Port n × Port n → T × A) (restore : T × A → Port n × Port n)
    (lossless : Function.LeftInverse restore save) :
    ((n+1).factorial * n.factorial) ^ 2 ≤ Fintype.card T * Fintype.card A := by
  rw [← fibre_size, ← Fintype.card_prod]
  exact Fintype.card_le_of_injective save lossless.injective

section Reserve

variable {G A T : Type*} [Fintype A] [DecidableEq G] [DecidableEq A] [Fintype T]

/-- Every initial microstate whose orbit reaches the sector at one of the
specified observations. Each observation is a permutation from the initial cut.
The geometry type can include disconnected intermediate states. -/
def hits (cut : T → Perm (G × A)) (goal : Finset G) : Finset (G × A) :=
  univ.biUnion fun t => (goal ×ˢ univ).map (cut t).symm.toEmbedding

theorem mem_hits (cut : T → Perm (G × A)) (goal : Finset G) (x : G × A) :
    x ∈ hits cut goal ↔ ∃ t, (cut t x).1 ∈ goal := by
  simp only [hits, mem_biUnion, mem_univ, true_and, mem_map, mem_product, and_true,
    Equiv.toEmbedding_apply, Equiv.symm_apply_eq]
  constructor
  · rintro ⟨t, y, hy, rfl⟩
    exact ⟨t, hy⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, _, ht, rfl⟩

theorem hits_card (cut : T → Perm (G × A)) (goal : Finset G) :
    (hits cut goal).card ≤ Fintype.card T * (goal.card * Fintype.card A) := by
  unfold hits
  apply card_biUnion_le.trans
  simp [card_product]

/-- Gravity XVIII §13, with multiplication in place of division. For a probability
mass p, input count I and concentration factor D, the cap is p(x) ≤ D/(I·|A|).
The entire auxiliary cardinality disappears, even at multiple observation times.
Normalization and nonnegativity of p are unnecessary for this upper bound. -/
theorem reversible_reserve [Nonempty A] (cut : T → Perm (G × A)) (goal : Finset G)
    (p : G × A → ℝ) (I : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (cap : ∀ x, I * p x * Fintype.card A ≤ D) :
    I * (∑ x ∈ hits cut goal, p x) ≤ Fintype.card T * D * goal.card := by
  have hA : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_of_pos_right hA).mp
  rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ _x ∈ hits cut goal, D := sum_le_sum fun x _ => cap x
    _ = ((hits cut goal).card : ℝ) * D := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card T * (goal.card * Fintype.card A) : ℕ) : ℝ) * D :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hits_card cut goal)) hD
    _ = _ := by simp only [Nat.cast_mul]; ring

/-- The factor T+1 covers all times 0,...,T for iterates of one reversible map. -/
theorem orbit_reserve [Nonempty A] (step : Perm (G × A)) (goal : Finset G)
    (time : ℕ) (p : G × A → ℝ) (I : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (cap : ∀ x, I * p x * Fintype.card A ≤ D) :
    I * (∑ x ∈ hits (fun t : Fin (time + 1) => step ^ t.val) goal, p x) ≤
      ((time + 1 : ℕ) : ℝ) * D * goal.card := by
  simpa only [Fintype.card_fin] using
    reversible_reserve (fun t : Fin (time + 1) => step ^ t.val) goal p I D hD cap

end Reserve

section Sharp

variable {A T : Type*} [Fintype A] [DecidableEq A] [Fintype T]

/-- A single reversible step on a cyclic list of geometries, carrying the
auxiliary state along unchanged. -/
def countdown (n : ℕ) (A : Type*) : Perm (Fin (n + 1) × A) :=
  Equiv.prodCongr (finRotate _).symm (Equiv.refl _)

omit [Fintype A] [DecidableEq A] in
theorem countdown_pow (x : Fin (n + 1) × A) (t : Fin (n + 1)) :
    ((countdown n A ^ t.val) x).1 = x.1 - t := by
  induction t using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_succ, pow_succ', Perm.mul_apply]
    change (finRotate _).symm ((countdown n A ^ i.val) x).1 = _
    rw [finRotate_symm_apply, ← Fin.val_castSucc i, ih, sub_sub, Fin.coeSucc_eq_succ]

/-- Distinct observation times inspect disjoint initial slices. -/
theorem countdown_hits (times : T ↪ Fin (n + 1)) :
    hits (fun t => countdown n A ^ (times t).val) {0} =
      (univ.map times) ×ˢ (univ : Finset A) := by
  ext x
  simp [mem_hits, countdown_pow, sub_eq_zero]
  simp [eq_comm]

/-- With uniform input and any positive auxiliary capacity, one dynamics and
one goal attain the reserve inequality at every choice of distinct observations
within a lap. Here I = n+1, D = 1, and the goal has size one. -/
theorem reserve_attained [Nonempty A] (times : T ↪ Fin (n + 1)) :
    ∃ p : Fin (n + 1) × A → ℝ,
      (∑ x, p x) = 1 ∧
      (∀ x, 0 ≤ p x ∧ ((n+1 : ℕ) : ℝ) * p x * Fintype.card A = 1) ∧
      ((n+1 : ℕ) : ℝ) *
        (∑ x ∈ hits (fun t => countdown n A ^ (times t).val) {0}, p x) =
        Fintype.card T := by
  let N := ((n + 1 : ℕ) : ℝ)
  let d := (Fintype.card A : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have h := mul_inv_cancel₀ (mul_pos hn hd).ne'
  refine ⟨fun _ => (N * d)⁻¹, ?_, ?_, ?_⟩
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact h
  · intro x
    refine ⟨(inv_pos.mpr (mul_pos hn hd)).le, ?_⟩
    rw [mul_right_comm]
    exact h
  · rw [countdown_hits, sum_const, nsmul_eq_mul, card_product, card_map, card_univ,
      card_univ, Nat.cast_mul]
    change N * (Fintype.card T * d * (N * d)⁻¹) = (Fintype.card T : ℝ)
    calc
      _ = Fintype.card T * (N * d * (N * d)⁻¹) := by ring
      _ = _ := by rw [h, mul_one]

end Sharp

end

end Distinctions.AssemblyCost
