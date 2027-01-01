module

public import Std

@[expose] public section

/-!
# One long-cycle test for all central phases

This reduction separates the representation theory from the estimates.
For a permutation, record its cycle lengths. A mode is a partition. Its
packet contains the permutations of this Robinson–Schensted shape.
Window events test monotonicity in fixed positions. Counting and Spectrum
give the inputs. Constructing characters and proving Robinson–Schensted
are outside this file.
-/

namespace LongCycles

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

variable {P M A : Type}

def unionOf (tests : List (P → Bool)) (x : P) : Bool := tests.any (· x)

theorem count_cover (xs : List P) (p q : P → Bool)
    (h : ∀ x ∈ xs, p x → q x) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have t := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have v := h a (List.mem_cons_self ..)
    rw [List.countP_cons, List.countP_cons]
    by_cases b : p a = true
    · simp [b, v b, t]
    · simp [b]; omega

theorem count_join (xs : List P) (p : P → Bool) (ps : List (P → Bool)) :
    xs.countP (unionOf (p :: ps)) ≤ xs.countP (unionOf ps) + xs.countP p := by
  induction xs with
  | nil => simp
  | cons y ys iy =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    have e : unionOf (p :: ps) y = (p y || unionOf ps y) := by simp [unionOf]
    rw [e]
    cases p y <;> cases unionOf ps y <;> simp <;> omega

theorem union_bound (xs : List P) (tests : List (P → Bool)) (d : Nat)
    (h : ∀ p ∈ tests, xs.countP p * d ≤ xs.length) :
    xs.countP (unionOf tests) * d ≤ tests.length * xs.length := by
  induction tests with
  | nil =>
    have z : xs.countP (unionOf []) = 0 := by
      simp [List.countP_eq_length_filter,unionOf]
    rw [z]; simp
  | cons p ps ih =>
    have t := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have u := h p (List.mem_cons_self ..)
    apply Nat.le_trans (Nat.mul_le_mul_right d (count_join xs p ps))
    rw [Nat.add_mul, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add t u


/-- Each cycle contributes its entire power to one variable in a monomial
of the Frobenius product. We allow arbitrary nonnegative base exponents
from the Vandermonde determinant, a relaxation of the support condition. -/
def Fits (width height : Nat) (cycles : List Nat) : Prop :=
  ∃ bins : List (List Nat), bins.flatten.Perm cycles ∧
    ∀ b ∈ bins, ∃ row shift base : Nat, row ≤ width ∧ shift < height ∧
      base + b.sum = row + shift

theorem summand_le {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e|e
    · omega
    · have := ih e; omega

def long (m : Nat) (cycles : List Nat) := cycles.any (fun c => decide (2*m < c))

theorem vanish {w h m : Nat} {cycles : List Nat}
    (sm : w < m ∧ h < m) (big : long m cycles) : ¬ Fits w h cycles := by
  rintro ⟨bins, perm, ok⟩
  obtain ⟨c,hc,hl⟩ := List.any_eq_true.mp big
  obtain ⟨b,hb,bc⟩ := List.mem_flatten.mp (perm.mem_iff.mpr hc)
  obtain ⟨row,shift,base,hr,hs,he⟩ := ok b hb
  have hbc := summand_le bc
  have : 2*m < c := of_decide_eq_true hl
  omega

/-- Mark is the length of the cycle of letter 1 minus one. Each window
tests one orientation on one set of m positions. For m = 0 include two
empty tests. For m > n the list of windows can be empty. -/
structure Counting (P M : Type) (n : Nat) where
  deck : List P
  modes : List M
  packet : M → List P
  width : M → Nat
  height : M → Nat
  cycles : P → List Nat
  mark : P → Nat
  windows : Nat → List (P → Bool)
  partition : (modes.flatMap packet).Perm deck
  marked : ∀ x ∈ deck, mark x + 1 ∈ cycles x
  uniformMark : ∀ i, deck.countP (fun x => decide (mark x = i)) * n ≤ deck.length
  number : ∀ m, (windows m).length * fact m ≤ 2 * n^m
  equiprobable : ∀ m, ∀ p ∈ windows m, deck.countP p * fact m ≤ deck.length
  schensted : ∀ m, ∀ i ∈ modes, ∀ x ∈ packet i,
    (m ≤ width i ∨ m ≤ height i) → unionOf (windows m) x

variable {n : Nat} (D : Counting P M n)

def exceptional (m : Nat) (i : M) := decide (m ≤ D.width i ∨ m ≤ D.height i)
def rejected (m : Nat) := D.modes.filter (exceptional D m)
def shortCount (m : Nat) := D.deck.countP (fun x => !(long m (D.cycles x)))

theorem marked_bound (m : Nat) : shortCount D m * n ≤ 2*m * D.deck.length := by
  let p (i : Nat) (x : P) := decide (D.mark x = i)
  let tests := (List.range (2*m)).map p
  have h := union_bound D.deck tests n (by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact D.uniformMark i)
  have c : shortCount D m ≤ D.deck.countP (unionOf tests) := by
    apply count_cover
    intro x hx hs
    have b : D.mark x < 2*m := by
      apply Nat.lt_of_not_ge
      intro hno
      have hl : long m (D.cycles x) := List.any_eq_true.mpr
        ⟨D.mark x + 1, D.marked x hx, decide_eq_true (by omega)⟩
      simp [hl] at hs
    exact List.any_eq_true.mpr ⟨p (D.mark x), List.mem_map.mpr
      ⟨D.mark x, List.mem_range.mpr b, rfl⟩, by simp [p]⟩
  rw [show tests.length = 2*m by simp [tests]] at h
  exact Nat.le_trans (Nat.mul_le_mul_right n c) h


def weight (is : List M) := (is.flatMap D.packet).length

theorem counted (m : Nat) (is : List M) (sub : is ⊆ D.modes) :
    weight D (is.filter (exceptional D m)) ≤
      (is.flatMap D.packet).countP (unionOf (D.windows m)) := by
  unfold weight
  induction is with
  | nil => simp
  | cons i is ih =>
    have tail := ih (fun _ hx => sub (List.mem_cons_of_mem i hx))
    rw [List.flatMap_cons, List.countP_append, List.filter_cons]
    split
    next hi =>
      have cover := List.countP_eq_length.mpr (fun x hx =>
        D.schensted m i (sub (List.mem_cons_self ..)) x hx (of_decide_eq_true hi))
      rw [List.flatMap_cons, List.length_append, cover]
      exact Nat.add_le_add_left tail _
    next => omega

theorem packet_bound (m : Nat) :
    weight D (rejected D m) * fact m ≤ (D.windows m).length * D.deck.length := by
  have h := counted D m D.modes (fun _ h => h)
  rw [D.partition.countP_eq] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ h)
    (union_bound D.deck _ _ (D.equiprobable m))

/-- Squared norm measured in units 1 / deck.length, rounded UP.
For a given time the modes already include their phases. Parseval for any
sublist gives an integer exactly, so the rounding costs nothing. Restriction
only deletes coordinates, never increasing squared norm. -/
def wave [Zero A] [Add A] (v : M → P → A) (is : List M) (x : P) : A :=
  is.foldr (fun i z => v i x + z) 0

def cut [Zero A] (m : Nat) (v : P → A) (x : P) :=
  if long m (D.cycles x) then v x else 0

structure Spectrum (D : Counting P M n) (A : Type) [Zero A] [Add A] where
  v : M → P → A
  energy : (P → A) → Nat
  zero_add : ∀ a : A, 0 + a = a
  restrict : ∀ (u w : P → A), (∀ x, u x = w x ∨ u x = 0) → energy u ≤ energy w
  parseval : ∀ is, is.Sublist D.modes → energy (wave v is) = weight D is
  frobenius : ∀ i ∈ D.modes, ∀ x, v i x ≠ 0 → Fits (D.width i) (D.height i) (D.cycles x)

variable [Zero A] [Add A] (S : Spectrum D A)

theorem same_on_long (m : Nat) (x : P) (hx : long m (D.cycles x))
    (is : List M) (sub : is ⊆ D.modes) :
    wave S.v is x = wave S.v (is.filter (exceptional D m)) x := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have t := ih (fun _ h => sub (List.mem_cons_of_mem i h))
    rw [List.filter_cons]
    split
    · exact congrArg (S.v i x + ·) t
    next hi =>
      have sm : D.width i < m ∧ D.height i < m := by
        simpa [exceptional, not_or] using hi
      have z : S.v i x = 0 := by
        apply Classical.byContradiction
        intro h
        exact vanish sm hx (S.frobenius i (sub (List.mem_cons_self ..)) x h)
      change S.v i x + wave S.v is x = _
      rw [z, S.zero_add, t]

def longMass (m : Nat) := S.energy (cut D m (wave S.v D.modes))

theorem projection (m : Nat) : longMass D S m ≤ weight D (rejected D m) := by
  unfold rejected longMass
  rw [← S.parseval _ List.filter_sublist]
  apply S.restrict
  intro x
  unfold cut
  split
  next h => exact Or.inl (same_on_long D S m x h D.modes (fun _ e => e))
  next => exact Or.inr rfl


/-- At every phase assignment the same fixed long-cycle event is rare.
This retains the exact window count, twice binomial(n,m) for permutations. -/
theorem uniform_tail (m : Nat) :
    longMass D S m * fact m ≤ (D.windows m).length * D.deck.length :=
  Nat.le_trans (Nat.mul_le_mul_right _ (projection D S m)) (packet_bound D m)

theorem tail_power (m : Nat) :
    longMass D S m * (fact m * fact m) ≤ 2 * n^m * D.deck.length := by
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (uniform_tail D S m))
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (D.number m)

/-- The last j factors in (h+j)! each dominate h. -/
theorem last_factors (h j : Nat) : h^j ≤ fact (h+j) := by
  induction j with
  | zero => rw [Nat.pow_zero]; exact fact_pos _
  | succ j ih =>
    rw [Nat.pow_succ, ← Nat.add_assoc, fact, Nat.mul_comm]
    exact Nat.mul_le_mul (by omega) ih

theorem rectangle (h : Nat) :
    (h^6)^h ≤ fact (4*h) * fact (4*h) := by
  have f := last_factors h (3*h)
  rw [show h + 3*h = 4*h by omega] at f
  have u := Nat.mul_le_mul f f
  rw [← Nat.pow_add, show 3*h + 3*h = 6*h by omega, Nat.pow_mul] at u
  exact u

theorem self_le_power (a k : Nat) (hk : 0 < k) : a ≤ a^k := by
  by_cases ha : a = 0
  · omega
  · simpa using Nat.pow_le_pow_right (show a > 0 by omega) (show 1 ≤ k by omega)

/-- Choose m = 4h. A loose threshold avoids transcendental estimates. -/
theorem enough_factorial (n h r : Nat) (hh : 0 < h)
    (large : 4*r*(32*r)^4 ≤ h*h) (small : n ≤ 32*r*h) :
    4*r*n^(4*h) ≤ fact (4*h) * fact (4*h) := by
  have z : 4*r*n^4 ≤ h^6 := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 4))
    rw [Nat.mul_pow, ← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ large)
    rw [show h*h = h^2 by simp [Nat.pow_succ], ← Nat.pow_add]
    exact Nat.le_refl _
  apply Nat.le_trans _ (rectangle h)
  rw [Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right ((n^4)^h) (self_le_power _ _ hh))
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left z h


/-- Two simultaneous error budgets. All probabilities use deck.length units. -/
theorem two_errors (m r : Nat) (hn : 0 < n) (hu : 2*r*(2*m) ≤ n)
    (hw : 4*r*n^m ≤ fact m * fact m) :
    r * (longMass D S m + shortCount D m) ≤ D.deck.length := by
  have a : 2*r*shortCount D m ≤ D.deck.length := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (marked_bound D m))
    rw [← Nat.mul_assoc, Nat.mul_comm D.deck.length]
    exact Nat.mul_le_mul_right _ hu
  have b : 2*r*longMass D S m ≤ D.deck.length := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (fact_pos m) (fact_pos m))
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (tail_power D S m))
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm D.deck.length]
    rw [show 2*r*2 = 4*r by omega]
    exact Nat.mul_le_mul_right _ hw
  rw [Nat.mul_assoc] at a b
  rw [Nat.mul_add]
  omega

def threshold (r : Nat) := (4*r*(32*r)^4 + 1) * (16*r)

/-- The same test works for every admissible spectrum. For r positive and
n above an explicit threshold the sum of both classification errors is
at most 1/r. On actual permutations this implies TV ≥ 1 - 1/r. The test
does not depend on the phases, so the estimate survives time averaging. -/
theorem separation (r : Nat) (hr : 0 < r) (hn : threshold r ≤ n) :
    ∃ m : Nat, ∀ (T : Spectrum D A),
      r * (longMass D T m + shortCount D m) ≤ D.deck.length := by
  let h := n / (16*r)
  have hc : 0 < 16*r := by omega
  have hh : 4*r*(32*r)^4 + 1 ≤ h := (Nat.le_div_iff_mul_le hc).mpr hn
  have hp : 0 < h := by omega
  have hl : 4*r*(32*r)^4 ≤ h*h := by
    have := Nat.mul_le_mul_right h hp
    rw [Nat.one_mul] at this
    omega
  have lower : 16*r*h ≤ n := Nat.mul_div_le n (16*r)
  have upper : n ≤ 32*r*h := by
    have a : 16*r*h + n % (16*r) = n := Nat.div_add_mod n (16*r)
    have b := Nat.mod_lt n hc
    have c := Nat.mul_le_mul_left (16*r) hp
    rw [Nat.mul_one] at c
    rw [show 32*r = 2*(16*r) by omega, Nat.mul_assoc]
    omega
  refine ⟨4*h, fun T => two_errors D T (4*h) r ?_ ?_ (enough_factorial n h r hp hl upper)⟩
  · exact Nat.lt_of_lt_of_le (Nat.mul_pos hc hp) lower
  · rw [show 2*(4*h) = 8*h by omega, ← Nat.mul_assoc, show 2*r*8 = 16*r by omega]
    exact lower


/- For one thousand cards the number of signed windows is
2 * choose(1000,95). The factorial identity avoids division. -/
set_option maxRecDepth 4096 in
theorem rare_1000 (C : Counting P M 1000) (T : Spectrum C A)
    (size : (C.windows 95).length * fact 95 * fact 905 = 2 * fact 1000) :
    10^13 * longMass C T 95 ≤ 2 * C.deck.length := by
  have h : 10^13 * (2 * fact 1000) ≤ 2 * fact 95 * fact 95 * fact 905 := by
    decide +kernel
  rw [← size, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
  have u := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right h (fact_pos _)) (fact_pos _)
  apply Nat.le_of_mul_le_mul_right _ (fact_pos 95)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (uniform_tail C T 95))
  rw [← Nat.mul_assoc, Nat.mul_right_comm 2]
  exact Nat.mul_le_mul_right _ u

end LongCycles
