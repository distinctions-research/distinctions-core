module

public import Std

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# The last witness bit, from support projectors to reduced matrices

Work in a common integer scale for the real and imaginary parts. With
d = 2^n and k > 0, a matrix A represents the state A/(d*k).
The main theorem proper_marginal uses the half-rank projector
condition A² = 2k A, tr A = d*k. The theorem support_of_purity
derives it under a purity cap of 2/d and orthogonality to all
one-site conjugates. Theorems support_offset_iff and
Involution.pauli_expansion characterize the centered witness.

These are exact algebraic statements for rational real and imaginary
entries. The arguments from von Neumann entropy to a flat spectrum
and from operational discrimination to orthogonal supports are separate.

A mask assigns every qubit to the reader or to the environment. The
partial trace below is a matrix on the reader's bits alone. It sums all
hidden diagonal indices, including the case of no visible qubits.
-/

namespace LastWitness

/-- Big-endian computational basis. -/
def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

variable {n a b : Nat}

def flip : {n : Nat} → Fin n → Bits n → Bits n
  | 0, i, _ => Fin.elim0 i
  | _+1, i, x => Fin.cases (!x.1, x.2) (fun j => (x.1, flip j x.2)) i

@[simp] theorem flip_twice (i : Fin n) (x : Bits n) : flip i (flip i x) = x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [flip]; rfl
    · simp [flip, ih]; rfl

/-- Sum over all words of length n, without an externally supplied list. -/
def total : {n : Nat} → (Bits n → Int) → Int
  | 0, f => f ()
  | n+1, f => total (n := n) (fun x => f (false, x)) + total (n := n) (fun x => f (true, x))

theorem total_flip (f : Bits n → Int) (i : Fin n) :
    total (fun x => f (flip i x)) = total f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [total, flip, Int.add_comm]
    · simp only [total, flip, Fin.cases_succ]
      rw [ih (fun x => f (false,x)) j, ih (fun x => f (true,x)) j]

theorem total_const (n : Nat) (k : Int) :
    total (n := n) (fun _ => k) = 2^n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Int.pow_succ, Int.mul_right_comm]; omega

theorem total_add (f g : Bits n → Int) :
    total (fun x => f x + g x) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun x => f (false,x)) (fun x => g (false,x)),
      ih (fun x => f (true,x)) (fun x => g (true,x))]
    omega

theorem total_sub (f g : Bits n → Int) :
    total (fun x => f x - g x) = total f - total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun x => f (false,x)) (fun x => g (false,x)),
      ih (fun x => f (true,x)) (fun x => g (true,x))]
    omega

theorem total_scale (k : Int) (f : Bits n → Int) :
    total (fun x => k * f x) = k * total f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, Int.mul_add, ih]

theorem total_nonneg (f : Bits n → Int) (h : ∀ x, 0 ≤ f x) : 0 ≤ total f := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [total]
    exact Int.add_nonneg (ih _ (fun x => h (false,x))) (ih _ (fun x => h (true,x)))

theorem total_zero (f : Bits n → Int) (h : ∀ x, 0 ≤ f x) (e : total f = 0) :
    ∀ x, f x = 0 := by
  induction n with
  | zero =>
    intro x
    change Unit at x
    cases x
    exact e
  | succ n ih =>
    rw [total] at e
    have l := total_nonneg (n := n) (fun x => f (false,x)) (fun x => h _)
    have r := total_nonneg (n := n) (fun x => f (true,x)) (fun x => h _)
    intro x
    change Bool × Bits n at x
    obtain ⟨t,x⟩ := x
    cases t
    · exact ih (fun y => f (false,y)) (fun y => h _) (by omega) x
    · exact ih (fun y => f (true,y)) (fun y => h _) (by omega) x

open Classical in
noncomputable def diag {α : Type} (k : Int) (x y : α) := if x = y then k else 0

theorem diag_pair (k : Int) (t u : Bool) (x y : Bits n) :
    diag (α := Bits (n+1)) k (t,x) (u,y) = if t = u then diag k x y else 0 := by
  have e : ((t,x) : Bits (n+1)) = (u,y) ↔ t = u ∧ x = y := Prod.mk.injEq .. |>.to_iff
  unfold diag
  rw [e]
  split <;> simp_all

theorem total_diag (f : Bits n → Int) (k : Int) (x : Bits n) :
    total (fun y => diag k x y * f y) = k * f x := by
  induction n with
  | zero =>
    change Unit at x
    cases x
    simp [total, diag]
  | succ n ih =>
    change Bool × Bits n at x
    obtain ⟨t,x⟩ := x
    cases t
    · rw [total]
      simp only [diag_pair, ↓reduceIte, Bool.false_eq_true, Int.zero_mul, total_const,
        Int.mul_zero, Int.add_zero]
      exact ih (fun y => f (false,y)) x
    · rw [total]
      simp only [diag_pair, ↓reduceIte, Bool.true_eq_false, Int.zero_mul, total_const,
        Int.mul_zero, Int.zero_add]
      exact ih (fun y => f (true,y)) x

/-- Gaussian integer entry, scaled before normalization. -/
structure Entry where
  re : Int
  im : Int
  deriving DecidableEq

def plus (u v : Entry) : Entry := ⟨u.re + v.re, u.im + v.im⟩
def times (u v : Entry) : Entry :=
  ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re⟩
def scale (k : Int) (u : Entry) : Entry := ⟨k * u.re, k * u.im⟩
def conj (u : Entry) : Entry := ⟨u.re, -u.im⟩
def sumEntries (f : Bits n → Entry) : Entry :=
  ⟨total (fun x => (f x).re), total (fun x => (f x).im)⟩

abbrev Matrix (n : Nat) := Bits n → Bits n → Entry
def mul (A B : Matrix n) : Matrix n :=
  fun x y => sumEntries (fun z => times (A x z) (B z y))
def traceRe (A : Matrix n) := total (fun x => (A x x).re)
def Hermitian (A : Matrix n) := ∀ x y, A y x = conj (A x y)
def changeBit (i : Fin n) (A : Matrix n) : Matrix n :=
  fun x y => A (flip i x) (flip i y)

theorem flip_hermitian {A : Matrix n} (h : Hermitian A) (i : Fin n) :
    Hermitian (changeBit i A) := fun x y => h (flip i x) (flip i y)

theorem trace_flip (A : Matrix n) (i : Fin n) :
    traceRe (changeBit i A) = traceRe A :=
  total_flip (fun x => (A x x).re) i

theorem sumEntries_flip (f : Bits n → Entry) (i : Fin n) :
    sumEntries (fun x => f (flip i x)) = sumEntries f := by
  unfold sumEntries
  rw [total_flip (fun x => (f x).re) i, total_flip (fun x => (f x).im) i]

/-- The conjugate of a product uses the same basis permutation in both factors. -/
theorem change_mul (A B : Matrix n) (i : Fin n) :
    mul (changeBit i A) (changeBit i B) = changeBit i (mul A B) := by
  funext x y
  exact sumEntries_flip (fun z => times (A (flip i x) z) (B z (flip i y))) i

def energy (v : Entry) := v.re * v.re + v.im * v.im
def pairing (v w : Entry) := v.re * w.re + v.im * w.im
def gap (k : Int) (v w : Entry) : Entry := ⟨v.re + w.re - k, v.im + w.im⟩

theorem sq_nonneg (t : Int) : 0 ≤ t*t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem energy_nonneg (u : Entry) : 0 ≤ energy u :=
  Int.add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem energy_eq_zero (v : Entry) (h : energy v = 0) : v = ⟨0,0⟩ := by
  obtain ⟨r,s⟩ := v
  change r*r+s*s = 0 at h
  have h₁ := sq_nonneg r
  have h₂ := sq_nonneg s
  have r0 : r = 0 := or_self_iff.mp (Int.mul_eq_zero.mp (by omega))
  have s0 : s = 0 := or_self_iff.mp (Int.mul_eq_zero.mp (by omega))
  rw [r0,s0]

theorem energy_gap (k : Int) (v w : Entry) :
    energy (gap k v w) = pairing v v + pairing w w + 2 * pairing v w
      - 2 * (k * v.re) - 2 * (k * w.re) + k * k := by
  simp only [gap, energy, pairing, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.mul_comm]
  omega

theorem traced_product (A B : Matrix n) (h : Hermitian B) (x : Bits n) :
    (mul A B x x).re = total (fun y => pairing (A x y) (B x y)) := by
  unfold mul sumEntries
  simp only [times, pairing, h x, conj, Int.mul_neg, Int.sub_neg]

theorem diag_square (x : Bits n) (k : Int) :
    total (fun y => diag k x y * diag k x y) = k*k := by
  rw [total_diag (diag k x)]
  simp [diag]

theorem row_gap (k : Int) (A B : Matrix n) (ha : Hermitian A) (hb : Hermitian B)
    (x : Bits n) :
    total (fun y => energy (gap (diag k x y) (A x y) (B x y))) =
      (mul A A x x).re + (mul B B x x).re + 2 * (mul A B x x).re
        - 2 * (k * (A x x).re) - 2 * (k * (B x x).re) + k*k := by
  rw [traced_product A A ha, traced_product B B hb, traced_product A B hb]
  simp only [energy_gap, total_add, total_sub, total_scale, diag_square, total_diag]

/-- A single site is enough for the Hilbert–Schmidt estimate. The
right side is an identity for all Hermitian matrices, including mixed
states of lower purity and pairs of nonorthogonal supports. -/
theorem gap_identity (k : Int) (A : Matrix n) (ha : Hermitian A) (i : Fin n)
    (ht : traceRe A = 2^n*k) :
    total (fun x => total (fun y =>
      energy (gap (diag (2*k) x y) (A x y) (changeBit i A x y)))) =
      2 * (traceRe (mul A A) + traceRe (mul A (changeBit i A)) - 2*k*traceRe A) := by
  have h : traceRe (mul (changeBit i A) (changeBit i A)) = traceRe (mul A A) := by
    rw [change_mul, trace_flip]
  have hh : 2*k*(2*(2^n*k)) = 2*(2*k*traceRe A) := by
    rw [ht]; ac_rfl
  have r := trace_flip A i
  unfold traceRe at h hh r ⊢
  simp only [row_gap _ _ _ ha (flip_hermitian ha i), total_add,
    total_sub, total_scale, total_const]
  rw [h,r,hh]
  omega

/-- One orthogonal flip already forces the normalized purity to be
at least 2 / 2^n. No premise on the purity of the flipped state is needed. -/
theorem purity_floor (k : Int) (A : Matrix n) (ha : Hermitian A)
    (ht : traceRe A = 2^n*k) (i : Fin n)
    (overlap : traceRe (mul A (changeBit i A)) = 0) :
    2*k*traceRe A ≤ traceRe (mul A A) := by
  have e := gap_identity k A ha i ht
  have p : 0 ≤ total (fun x => total (fun y =>
      energy (gap (diag (2*k) x y) (A x y) (changeBit i A x y)))) :=
    total_nonneg _ (fun _ => total_nonneg _ (fun _ => energy_nonneg _))
  omega

/-- Scale factor on the entire identity matrix. -/
noncomputable def eye (n : Nat) (k : Int) : Matrix n :=
  fun x y => ⟨diag k x y, 0⟩

theorem complement_from_purity (k : Int) (A : Matrix n) (ha : Hermitian A)
    (ht : traceRe A = 2^n*k) (budget : traceRe (mul A A) ≤ 2*k*traceRe A)
    (i : Fin n) (overlap : traceRe (mul A (changeBit i A)) = 0) :
    ∀ x y, plus (A x y) (changeBit i A x y) = eye n (2*k) x y := by
  let cost (x y : Bits n) := energy (gap (diag (2*k) x y) (A x y) (changeBit i A x y))
  have rows (x : Bits n) : 0 ≤ total (cost x) := total_nonneg _ (fun _ => energy_nonneg _)
  have h₁ : 0 ≤ total (fun x => total (cost x)) := total_nonneg _ rows
  have e : total (fun x => total (cost x)) = 0 := by
    have eq : total (fun x => total (cost x)) = _ := gap_identity k A ha i ht
    omega
  intro x y
  have row := total_zero _ rows e x
  have cell := total_zero (cost x) (fun _ => energy_nonneg _) row y
  have z := energy_eq_zero _ cell
  simp only [gap, Entry.mk.injEq] at z
  simp only [plus, eye, Entry.mk.injEq]
  omega

/-- Half-rank support projector in units of 2k. Only the global state
has a spectral premise. No marginal is part of the data. -/
structure Support (k : Int) (A : Matrix n) : Prop where
  positive : 0 < k
  selfAdjoint : Hermitian A
  trace : traceRe A = 2^n*k
  projector : ∀ x y, mul A A x y = scale (2*k) (A x y)
  disjoint : ∀ (i : Fin n) x y, mul A (changeBit i A) x y = ⟨0,0⟩

theorem Support.complement {k : Int} {A : Matrix n} (h : Support k A) (i : Fin n) :
    ∀ x y, plus (A x y) (changeBit i A x y) = eye n (2*k) x y := by
  apply complement_from_purity k A h.selfAdjoint h.trace
  · have p : traceRe (mul A A) = 2*k*traceRe A := by
      simp only [traceRe, h.projector, scale, total_scale]
    omega
  · simp only [traceRe, h.disjoint, total_const, Int.mul_zero]

/-- An ordered partition of the qubits into a visible word of length a
and a hidden word of length b. Each binary mask appears once. -/
inductive Cut : Nat → Nat → Nat → Type
  | empty : Cut 0 0 0
  | keep {n a b : Nat} : Cut n a b → Cut (n+1) (a+1) b
  | hide {n a b : Nat} : Cut n a b → Cut (n+1) a (b+1)

theorem Cut.size (c : Cut n a b) : n = a + b := by
  induction c with
  | empty => rfl
  | keep _ ih | hide _ ih => omega

def combine {n a b : Nat} : Cut n a b → Bits a → Bits b → Bits n
  | .empty, _, _ => ()
  | .keep c, x, u => (x.1, combine c x.2 u)
  | .hide c, x, u => (u.1, combine c x u.2)

theorem combine_injective (c : Cut n a b) (x y : Bits a) (u : Bits b) :
    combine c x u = combine c y u ↔ x = y := by
  constructor
  · induction c with
    | empty => intro _; change Unit at x y; cases x; cases y; rfl
    | @keep n a b c ih =>
      intro h
      change Bool × Bits a at x y
      obtain ⟨x₀,x⟩ := x
      obtain ⟨y₀,y⟩ := y
      change ((x₀, combine c x u) : Bool × Bits n) = (y₀, combine c y u) at h
      have eq := Prod.mk.inj h
      exact Prod.ext eq.1 (ih _ _ _ eq.2)
    | @hide n a b c ih =>
      intro h
      change ((u.1, combine c x u.2) : Bool × Bits n) = (u.1, combine c y u.2) at h
      exact ih _ _ _ (Prod.mk.inj h).2
  · intro h; rw [h]

/-- Every hidden bit can be toggled by a physical site without
changing any visible coordinate. -/
theorem lift_flip (c : Cut n a b) (j : Fin b) :
    ∃ i : Fin n, ∀ x u, flip i (combine c x u) = combine c x (flip j u) := by
  induction c with
  | empty => exact Fin.elim0 j
  | keep c ih =>
    obtain ⟨i, h⟩ := ih j
    exact ⟨i.succ, fun x u => by simp [combine, flip, h]⟩
  | hide c ih =>
    refine Fin.cases ?_ (fun l => ?_) j
    · exact ⟨0, fun x u => by simp [combine, flip]⟩
    · obtain ⟨i,h⟩ := ih l
      exact ⟨i.succ, fun x u => by simp [combine, flip, h]⟩

/-- The literal sum over the matching hidden row and column. -/
def partialTrace (c : Cut n a b) (A : Matrix n) : Matrix a :=
  fun x y => sumEntries (fun u => A (combine c x u) (combine c y u))

theorem trace_add (c : Cut n a b) (A B : Matrix n) (x y : Bits a) :
    partialTrace c (fun u v => plus (A u v) (B u v)) x y =
      plus (partialTrace c A x y) (partialTrace c B x y) := by
  simp only [partialTrace, sumEntries, plus, total_add]

theorem trace_eye (c : Cut n a b) (k : Int) :
    partialTrace c (eye n k) = eye a (2^b*k) := by
  have h (x y : Bits a) (u : Bits b) :
      diag k (combine c x u) (combine c y u) = diag k x y := by
    by_cases eq : x = y
    · simp [diag, eq]
    · have ne := mt (combine_injective c x y u).mp eq
      simp [diag, eq, ne]
  funext x y
  simp only [partialTrace, eye, sumEntries, h, total_const, Int.mul_zero]
  unfold diag
  split <;> simp

theorem trace_hidden (c : Cut n a b) (A : Matrix n) (j : Fin b) :
    ∃ i : Fin n, partialTrace c (changeBit i A) = partialTrace c A := by
  obtain ⟨i, h⟩ := lift_flip c j
  refine ⟨i, ?_⟩
  funext x y
  simp only [partialTrace, changeBit, h]
  exact sumEntries_flip (fun u => A (combine c x u) (combine c y u)) j

theorem marginal_of_complement (c : Cut n a b) (A : Matrix n) (j : Fin b)
    (k : Int) (h : ∀ i x y, plus (A x y) (changeBit i A x y) = eye n (2*k) x y) :
    partialTrace c A = eye a (2^b*k) := by
  obtain ⟨i, hi⟩ := trace_hidden c A j
  have same : (fun x y => plus (A x y) (changeBit i A x y)) = eye n (2*k) :=
    funext fun x => funext fun y => h i x y
  funext x y
  have e := trace_add c A (changeBit i A) x y
  rw [same, trace_eye, hi] at e
  have dbl : (2:Int)^b*(2*k) = 2*(2^b*k) := by ac_rfl
  rw [dbl] at e
  generalize partialTrace c A x y = v at e ⊢
  obtain ⟨r,s⟩ := v
  simp only [eye, plus, diag, Entry.mk.injEq] at e ⊢
  split <;> split at e <;> simp_all <;> omega

def hits (A : Matrix n) : List (Fin n) → Matrix n
  | [] => A
  | i::rest => changeBit i (hits A rest)

theorem flip_eye (i : Fin n) (k : Int) (x y : Bits n) :
    eye n k (flip i x) (flip i y) = eye n k x y := by
  by_cases e : x = y
  · simp [eye, diag, e]
  · have h : flip i x ≠ flip i y := by
      intro he
      apply e
      simpa using congrArg (flip i) he
    simp [eye, diag, e, h]

theorem flips_commute (i j : Fin n) (x : Bits n) :
    flip i (flip j x) = flip j (flip i x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun t => ?_) i <;>
      refine Fin.cases ?_ (fun u => ?_) j <;> simp [flip, ih]

theorem hits_complement (k : Int) (A : Matrix n)
    (h : ∀ i x y, plus (A x y) (changeBit i A x y) = eye n (2*k) x y)
    (is : List (Fin n)) (j : Fin n) (x y : Bits n) :
    plus (hits A is x y) (changeBit j (hits A is) x y) = eye n (2*k) x y := by
  induction is generalizing x y with
  | nil => exact h j x y
  | cons i is ih =>
    simp only [hits, changeBit]
    rw [flips_commute i j x, flips_commute i j y]
    exact (ih (flip i x) (flip i y)).trans (flip_eye _ _ _ _)

/-- After any finite sequence of flips, including repeated hits and
the empty sequence, every proper marginal is exactly the scaled
identity. Dividing by the original trace 2^n k gives I / 2^a. -/
theorem proper_marginal {k : Int} {A : Matrix n} (h : Support k A)
    (c : Cut n a b) (proper : a < n) (is : List (Fin n)) :
    partialTrace c (hits A is) = eye a (2^b*k) := by
  have sz := c.size
  exact marginal_of_complement c (hits A is) ⟨0, by omega⟩ k (hits_complement k A h.complement is)

/-- Interleaving the kept and hidden bits counts every basis word
exactly once, including both empty cuts. -/
theorem total_cut (c : Cut n a b) (f : Bits n → Int) :
    total (fun x => total (fun u => f (combine c x u))) = total f := by
  induction c with
  | empty => rfl
  | keep c ih =>
    simp only [total, combine]
    rw [ih (fun z => f (false,z)), ih (fun z => f (true,z))]
  | hide c ih =>
    simp only [total, combine, total_add]
    rw [ih (fun z => f (false,z)), ih (fun z => f (true,z))]

theorem partialTrace_preserves_trace (c : Cut n a b) (A : Matrix n) :
    traceRe (partialTrace c A) = traceRe A :=
  total_cut c (fun x => (A x x).re)

/-- Products by diagonal matrices reduce to row scaling. -/
noncomputable def diagonal (f : Bits n → Int) : Matrix n :=
  fun x y => ⟨diag (f x) x y,0⟩

theorem diagonal_mul (f : Bits n → Int) (A : Matrix n) (x y : Bits n) :
    mul (diagonal f) A x y = scale (f x) (A x y) := by
  simp only [mul, diagonal, sumEntries, times, Int.zero_mul, Int.sub_zero,
    Int.add_zero, total_diag, scale]

theorem mul_eye (A : Matrix n) (k : Int) (x y : Bits n) :
    mul A (eye n k) x y = scale k (A x y) := by
  have h (z : Bits n) : diag k z y = diag k y z := by
    unfold diag
    split <;> split <;> simp_all
  simp only [mul, eye, sumEntries, times, Int.mul_zero, Int.sub_zero,
    Int.zero_add, h, scale]
  rw [show (fun z => (A x z).re * diag k y z) = (fun z => diag k y z * (A x z).re)
        from funext fun _ => Int.mul_comm _ _,
    show (fun z => (A x z).im * diag k y z) = (fun z => diag k y z * (A x z).im)
        from funext fun _ => Int.mul_comm _ _]
  simp only [total_diag]

theorem times_add (u v w : Entry) :
    times u (plus v w) = plus (times u v) (times u w) := by
  simp only [times, plus, Int.mul_add, Entry.mk.injEq]
  omega

theorem mul_add (A B C : Matrix n) (x y : Bits n) :
    mul A (fun u v => plus (B u v) (C u v)) x y =
      plus (mul A B x y) (mul A C x y) := by
  simp only [mul, sumEntries, times_add]
  simp only [plus, total_add]

/-- There is no need to assume a projector separately. A purity budget
tr(ρ²) ≤ 2/2^n and zero products with all one-site conjugates force it.
The hypothesis n > 0 excludes the empty experiment. -/
theorem support_of_purity {k : Int} {A : Matrix n} (hn : 0 < n) (hk : 0 < k)
    (ha : Hermitian A) (ht : traceRe A = 2^n*k)
    (budget : traceRe (mul A A) ≤ 2*k*traceRe A)
    (disjoint : ∀ (i : Fin n) x y, mul A (changeBit i A) x y = ⟨0,0⟩) :
    Support k A := by
  refine ⟨hk, ha, ht, ?_, disjoint⟩
  intro x y
  let i : Fin n := ⟨0,hn⟩
  have overlap : traceRe (mul A (changeBit i A)) = 0 := by
    simp only [traceRe, disjoint, total_const, Int.mul_zero]
  have e : (fun u v => plus (A u v) (changeBit i A u v)) = eye n (2*k) :=
    funext fun u => funext fun v => complement_from_purity k A ha ht budget i overlap u v
  have h := mul_add A A (changeBit i A) x y
  rw [e, mul_eye, disjoint] at h
  simpa [plus] using h.symm

/-! ## Realization by the parity state -/

def odd : {n : Nat} → Bits n → Bool
  | 0, _ => false
  | _+1, x => x.1 ^^ odd x.2

theorem odd_flip (i : Fin n) (x : Bits n) : odd (flip i x) = !(odd x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [flip, odd, Fin.cases_zero, Fin.cases_succ, ih] <;>
      cases x.1 <;> cases odd x.2 <;> rfl

def parityWeight (k : Int) (x : Bits n) : Int := if odd x then 0 else 2*k

theorem parity_total (k : Int) (hn : 0 < n) :
    total (n := n) (parityWeight k) = 2^n*k := by
  let i : Fin n := ⟨0,hn⟩
  have e : (fun x => parityWeight k x + parityWeight k (flip i x)) = fun _ => 2*k := by
    funext x
    simp only [parityWeight, odd_flip]
    cases odd x <;> simp
  have t := congrArg (total (n := n)) e
  rw [total_add, total_flip (parityWeight k) i, total_const,
    show (2:Int)^n*(2*k) = 2*(2^n*k) by ac_rfl] at t
  omega

/-- An explicit example for every nonempty register and positive scale. -/
theorem parity_support (hn : 0 < n) {k : Int} (hk : 0 < k) :
    Support k (diagonal (n := n) (parityWeight k)) := by
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · simp [diagonal, diag, h, conj]
    · simp [diagonal, diag, h, Ne.symm h, conj]
  · simpa [traceRe, diagonal, diag] using parity_total k hn
  · intro x y
    rw [diagonal_mul]
    simp only [scale, diagonal, parityWeight, diag]
    cases odd x <;> simp
  · intro i x y
    rw [diagonal_mul]
    simp only [scale, changeBit, diagonal, parityWeight, odd_flip, diag]
    cases odd x <;> simp

/-! ## Characterization of the entire equality family -/

/-- W has eigenvalues ±k in this normalization. Its one-site X
conjugates are all -W. A zero trace follows from any such site. -/
structure Involution (k : Int) (W : Matrix n) : Prop where
  selfAdjoint : Hermitian W
  square : mul W W = eye n (k*k)
  anti : ∀ i x y, plus (W x y) (changeBit i W x y) = ⟨0,0⟩

theorem Involution.traceless {k : Int} {W : Matrix n} (h : Involution k W) (hn : 0 < n) :
    traceRe W = 0 := by
  let i : Fin n := ⟨0, hn⟩
  have z : (fun x => (W x x).re + (changeBit i W x x).re) = fun _ => (0 : Int) :=
    funext fun x => congrArg Entry.re (h.anti i x x)
  have e := congrArg (total (n := n)) z
  have t := trace_flip W i
  unfold traceRe at t ⊢
  rw [total_add, total_const, Int.mul_zero, t] at e
  omega

noncomputable def centered (k : Int) (A : Matrix n) : Matrix n :=
  fun x y => ⟨(A x y).re - diag k x y, (A x y).im⟩

noncomputable def offset (k : Int) (W : Matrix n) : Matrix n :=
  fun x y => plus (W x y) (eye n k x y)

theorem offset_centered (k : Int) (A : Matrix n) : offset k (centered k A) = A := by
  funext x y
  simp [offset, centered, plus, eye]

theorem times_add_left (u v w : Entry) :
    times (plus u v) w = plus (times u w) (times v w) := by
  simp only [times, plus, Int.add_mul, Entry.mk.injEq]
  omega

theorem mul_add_left (A B C : Matrix n) (x y : Bits n) :
    mul (fun u v => plus (A u v) (B u v)) C x y =
      plus (mul A C x y) (mul B C x y) := by
  simp only [mul, sumEntries, times_add_left]
  simp only [plus, total_add]

theorem eye_mul (A : Matrix n) (k : Int) (x y : Bits n) :
    mul (eye n k) A x y = scale k (A x y) :=
  diagonal_mul (fun _ => k) A x y

theorem square_offset (k : Int) (W : Matrix n) (x y : Bits n) :
    mul (offset k W) (offset k W) x y = scale (2*k) (offset k W x y) ↔
    mul W W x y = eye n (k*k) x y := by
  unfold offset
  rw [mul_add_left, mul_add, mul_eye, eye_mul]
  generalize W x y = v
  generalize mul W W x y = p
  obtain ⟨r,s⟩ := v
  obtain ⟨l,m⟩ := p
  simp only [eye, diag, scale, plus, Entry.mk.injEq]
  split <;> simp only [Int.add_mul, Int.mul_add, Int.mul_zero, Int.mul_assoc] <;> omega

theorem anti_offset (k : Int) (W : Matrix n) (i : Fin n) (x y : Bits n) :
    plus (offset k W x y) (changeBit i (offset k W) x y) = eye n (2*k) x y ↔
    plus (W x y) (changeBit i W x y) = ⟨0,0⟩ := by
  unfold changeBit offset
  rw [flip_eye]
  simp only [plus, eye, diag, Entry.mk.injEq]
  split <;> omega

theorem selfAdjoint_offset (k : Int) (W : Matrix n) :
    Hermitian (offset k W) ↔ Hermitian W := by
  have s (x y : Bits n) : diag k y x = diag k x y := by
    unfold diag; split <;> split <;> simp_all
  constructor
  · intro h x y
    have e := h x y
    unfold offset at e
    simp only [plus, eye, s x y, conj, Entry.mk.injEq] at e
    have eq : (W y x).re = (W x y).re := by omega
    have f : (W y x).im = -(W x y).im := by omega
    rw [show W y x = ⟨(W y x).re,(W y x).im⟩ from rfl, eq, f]
    rfl
  · intro h x y
    simp only [offset, h x y, plus, eye, s x y, conj, Int.add_zero]

/-- Characterize all optimal supports, in both directions. The reverse
direction derives orthogonality of the supports as a matrix equality. -/
theorem support_offset_iff (hn : 0 < n) {k : Int} (hk : 0 < k) (W : Matrix n) :
    Support k (offset k W) ↔ Involution k W := by
  constructor
  · intro h
    refine ⟨(selfAdjoint_offset k W).mp h.selfAdjoint, ?_, ?_⟩
    · funext x y
      exact (square_offset k W x y).mp (h.projector x y)
    · intro i x y
      exact (anti_offset k W i x y).mp (h.complement i x y)
  · intro h
    have p (x y : Bits n) :
        mul (offset k W) (offset k W) x y = scale (2*k) (offset k W x y) :=
      (square_offset k W x y).mpr (congrFun (congrFun h.square x) y)
    refine ⟨hk, (selfAdjoint_offset k W).mpr h.selfAdjoint, ?_, p, ?_⟩
    · have ht := h.traceless hn
      unfold traceRe at ht ⊢
      simp [offset, plus, eye, diag, total_add, total_const, ht]
    · intro i x y
      have comp : (fun u v => plus (offset k W u v) (changeBit i (offset k W) u v)) =
          eye n (2*k) :=
        funext fun u => funext fun v => (anti_offset k W i u v).mpr (h.anti i u v)
      have e := mul_add (offset k W) (offset k W) (changeBit i (offset k W)) x y
      rw [comp, mul_eye, p] at e
      generalize mul (offset k W) (changeBit i (offset k W)) x y = z at e ⊢
      obtain ⟨r,s⟩ := z
      simp only [scale, plus, Entry.mk.injEq] at e ⊢
      omega

theorem Support.involution {k : Int} {A : Matrix n} (h : Support k A) (hn : 0 < n) :
    Involution k (centered k A) := by
  apply (support_offset_iff hn h.positive _).mp
  rw [offset_centered]
  exact h

/-! ## Which Pauli strings can occur?

The monomial Z^{⊗n} X^s is a tensor of Z at zero bits of s and
ZX = iY at one bits. We keep the powers of i in the string, so all
coefficients are the actual entries of the first row.
-/

def blank : (n : Nat) → Bits n
  | 0 => ()
  | n+1 => (false, blank n)

def xorBits : {n : Nat} → Bits n → Bits n → Bits n
  | 0, _, _ => ()
  | _+1, x, y => (x.1 ^^ y.1, xorBits x.2 y.2)

def sign (x : Bits n) : Int := if odd x then -1 else 1

theorem sign_cons (t : Bool) (x : Bits n) :
    sign (n := n+1) (t,x) = if t then -sign x else sign x := by
  simp only [sign, odd]
  cases t <;> by_cases h : odd x = true <;> simp [h]

theorem signed_rows (f : Bits n → Bits n → Int)
    (h : ∀ (i : Fin n) x y, f x y + f (flip i x) (flip i y) = 0) (x y : Bits n) :
    f x y = sign x * f (blank n) (xorBits x y) := by
  induction n with
  | zero =>
    change Unit at x y
    cases x; cases y
    simp [blank, xorBits, sign, odd]
  | succ n ih =>
    change Bool × Bits n at x y
    obtain ⟨t,x⟩ := x
    obtain ⟨u,y⟩ := y
    have next (v : Bool) : f (false,x) (v,y) =
        sign x * f (false, blank n) (v, xorBits x y) := by
      apply ih (fun p q => f (false,p) (v,q))
      intro i p q
      simpa [flip] using h i.succ (false,p) (v,q)
    rw [sign_cons]
    cases t
    · simpa [blank, xorBits] using next u
    · have e := h 0 (true,x) (u,y)
      simp only [flip, Fin.cases_zero, Bool.not_true] at e
      rw [next] at e
      simp [blank, xorBits, Int.neg_mul]
      omega

/-- Matrix element of Z^{⊗n} X^s in the computational basis. -/
noncomputable def stringEntry (s x y : Bits n) : Int :=
  diag (sign x) (xorBits x y) s

theorem Involution.pauli_expansion {k : Int} {W : Matrix n} (h : Involution k W)
    (x y : Bits n) :
    W x y = sumEntries (fun s => scale (stringEntry s x y) (W (blank n) s)) := by
  have r := signed_rows (fun p q => (W p q).re)
    (fun i p q => congrArg Entry.re (h.anti i p q)) x y
  have s := signed_rows (fun p q => (W p q).im)
    (fun i p q => congrArg Entry.im (h.anti i p q)) x y
  simp only [sumEntries, scale, stringEntry, total_diag]
  exact (show W x y = ⟨(W x y).re, (W x y).im⟩ from rfl).trans
    (by rw [r,s])

/-- A non-diagonal family. Here W = i k Z^{⊗n} X_i has purely
imaginary coherences and no diagonal entries. -/
noncomputable def coherent (i : Fin n) (k : Int) : Matrix n :=
  fun x y => ⟨0, diag (sign x*k) (flip i x) y⟩

theorem sign_flip (i : Fin n) (x : Bits n) : sign (flip i x) = -sign x := by
  unfold sign
  rw [odd_flip]
  by_cases h : odd x = true <;> simp [h]

theorem sign_square (x : Bits n) (k : Int) :
    sign x*k*(sign x*k) = k*k := by
  unfold sign
  split <;> simp [Int.neg_mul, Int.mul_neg]

theorem coherent_involution (i : Fin n) (k : Int) :
    Involution k (coherent i k) := by
  constructor
  · intro x y
    by_cases h : flip i x = y
    · subst y
      simp [coherent, diag, conj, sign_flip, Int.neg_mul]
    · have g : flip i y ≠ x := by
        intro e
        apply h
        rw [← e, flip_twice]
      simp [coherent, diag, conj, h, g]
  · funext x y
    simp only [mul, sumEntries, times, coherent, Int.zero_mul, Int.mul_zero,
      Int.add_zero, total_const, total_sub, total_diag, flip_twice, sign_flip,
      eye, Entry.mk.injEq]
    unfold diag
    split <;> simp [Int.neg_mul, Int.mul_neg, sign_square]
  · intro j x y
    simp only [plus, coherent, changeBit, flips_commute i j, sign_flip]
    by_cases h : flip i x = y
    · simp [h, diag, Int.neg_mul]; omega
    · have g : flip j (flip i x) ≠ flip j y := by
        intro e; apply h; simpa using congrArg (flip j) e
      simp [h, g, diag]

theorem coherent_support (i : Fin n) {k : Int} (hk : 0 < k) :
    Support k (offset k (coherent i k)) :=
  (support_offset_iff (Nat.zero_lt_of_lt i.isLt) hk _).mpr (coherent_involution i k)

end LastWitness
