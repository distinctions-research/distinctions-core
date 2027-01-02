module

public import Std

@[expose] public section

/-! C19 sections 22--25. A sign derived from alternating changes of the response
sequence, as a statement about binary Pauli exponents on an ordered full tree. -/

namespace Distinctions.C19.Shape

/-- Reversal symmetry and a nonconstant two-bit instruction force XOR up to a bit. -/
theorem two_orbits (f : Bool → Bool → Bool)
    (symmetry : ∀ a b, f (!a) (!b) = f a b)
    (nonconstant : ∃ a b, f a b ≠ f false false) :
    ∀ a b, f a b = (a ^^ b ^^ f false false) := by
  have ee : f true true = f false false := symmetry false false
  have ne : f true false = f false true := symmetry false true
  have diff : f false true ≠ f false false := by
    obtain ⟨x,y,h⟩ := nonconstant
    cases x <;> cases y
    · exact (h rfl).elim
    · exact h
    · rwa [ne] at h
    · exact (h ee).elim
  have opp : f false true = (! f false false) := by
    revert diff
    cases f false true <;> cases f false false <;> decide
  intro a b
  cases a <;> cases b <;> simp [ee, ne, opp]

/-- Requests begin one event after the first response being encoded. -/
def requests (c prev : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => (prev ^^ x ^^ c) :: requests c x xs

def decode (c prev : Bool) : List Bool → List Bool
  | [] => []
  | d :: ds => (prev ^^ d ^^ c) :: decode c (prev ^^ d ^^ c) ds

theorem cancel (a b c : Bool) : (a ^^ (a ^^ b ^^ c) ^^ c) = b := by
  cases a <;> cases b <;> cases c <;> decide

theorem decode_requests (xs : List Bool) (c prev : Bool) :
    decode c prev (requests c prev xs) = xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp only [requests, decode, cancel, ih]

theorem requests_decode (ds : List Bool) (c prev : Bool) :
    requests c prev (decode c prev ds) = ds := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih => simp only [requests, decode, cancel, ih]

theorem calibrate (p x c : Bool) : ((p ^^ x ^^ c) ^^ p ^^ x) = c := by
  cases p <;> cases x <;> cases c <;> decide

/-- The two possible ambiguity generators are obtained by taking step false or true. -/
def pattern (step first : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => first :: pattern step (first ^^ step) n

theorem ambiguity (ds : List Bool) (p q c d : Bool) :
    List.zipWith (fun x y : Bool => x ^^ y) (decode c p ds) (decode d q ds) =
       pattern (c ^^ d) ((p ^^ q) ^^ (c ^^ d)) ds.length := by
  induction ds generalizing p q with
  | nil => rfl
  | cons b ds ih =>
    have eq : ((p ^^ b ^^ c) ^^ (q ^^ b ^^ d)) = ((p ^^ q) ^^ (c ^^ d)) := by
      cases p <;> cases q <;> cases b <;> cases c <;> cases d <;> decide
    simp only [decode, List.zipWith, List.length_cons, pattern, ih, eq]

inductive Tree
  | leaf
  | fork (left right : Tree)
open Tree

def forks : Tree → Nat
  | leaf => 0
  | fork l r => 1 + forks l + forks r

def events : Tree → Nat
  | leaf => 1
  | fork l r => 1 + events l + events r

theorem odd_size (t : Tree) : events t = 2 * forks t + 1 := by
  induction t with
  | leaf => rfl
  | fork l r il ir => simp only [events, forks]; omega

/-- Phase after n moves through an alternating stream. -/
def advance (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => advance (!b) n

theorem advance_pairs (b : Bool) (n : Nat) : advance b (2*n) = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [advance, Bool.not_not, ih]

theorem next_child (b : Bool) (t : Tree) : advance (!b) (events t) = b := by
  rw [odd_size, advance, Bool.not_not, advance_pairs]

def weight : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + weight bs

theorem constant_count (n : Nat) :
    weight (pattern false true n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pattern, weight, ih, Nat.add_comm]

theorem constant_flips (t : Tree) :
    weight (pattern false true (events t)) % 2 = 1 := by
  rw [constant_count, odd_size]
  omega

theorem pairs (n : Nat) (b : Bool) : weight (pattern true b (2*n)) = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    cases b <;> simp [pattern, weight, ih, Nat.add_comm]

theorem child_count (t : Tree) (b : Bool) :
    weight (pattern true b (events t)) = forks t + b.toNat := by
  rw [odd_size, pattern, weight, pairs, Nat.add_comm]

/-- For each parent, the two entries give the integer multiplicities of Y and Z.
    The first response belongs to the parent, followed by left then right. -/
def changes : Tree → Bool → List (Nat × Nat)
  | leaf, _ => []
  | fork l r, b =>
    let right := advance (!b) (events l)
    (weight (pattern true (!b) (events l)), weight (pattern true right (events r))) ::
      (changes l (!b) ++ changes r right)

/-- Each Y or Z contributes one crossing against the constant flip X.
    Multiplicities are exact up to the final reduction modulo two. -/
def crossings : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: rest => a+b+crossings rest

theorem crossings_append (xs ys : List (Nat × Nat)) :
    crossings (xs ++ ys) = crossings xs + crossings ys := by
  induction xs with
  | nil => simp [crossings]
  | cons x xs ih => simp [crossings, ih, Nat.add_assoc]

def subtreeSum : Tree → Nat
  | leaf => 0
  | fork l r => forks (fork l r) + subtreeSum l + subtreeSum r

theorem crossing_count (t : Tree) (b : Bool) :
    crossings (changes t b) = subtreeSum t := by
  induction t generalizing b with
  | leaf => rfl
  | fork l r il ir =>
    simp only [changes, next_child, child_count, crossings, crossings_append, il, ir,
      subtreeSum, forks]
    cases b <;> simp <;> omega

def depthSum : Tree → Nat → Nat
  | leaf, _ => 0
  | fork l r, d => (d+1) + depthSum l (d+1) + depthSum r (d+1)

theorem count_ancestors (t : Tree) (d : Nat) :
    depthSum t d = subtreeSum t + d * forks t := by
  induction t generalizing d with
  | leaf => simp [depthSum, subtreeSum, forks]
  | fork l r il ir =>
    simp only [depthSum, il, ir, subtreeSum, forks, Nat.mul_add, Nat.mul_one,
      Nat.add_mul, Nat.one_mul]
    omega

theorem commutation_parity (t : Tree) (b : Bool) :
    crossings (changes t b) % 2 = depthSum t 0 % 2 := by
  simp [crossing_count, count_ancestors]


/-- A local unequal pair certifies that the alternating correction can be
    neither the identity nor the constant correction X on all forks. -/
theorem unequal_pair (t : Tree) (b : Bool) (positive : t ≠ leaf) :
    ∃ p ∈ changes t b, p.1 % 2 ≠ p.2 % 2 := by
  induction t generalizing b with
  | leaf => exact (positive rfl).elim
  | fork l r il ir =>
    by_cases hl : l = leaf
    · by_cases hr : r = leaf
      · subst l
        subst r
        cases b <;> simp [changes, advance, events, weight, pattern]
      · obtain ⟨p,hp,ne⟩ := ir b hr
        exact ⟨p, by simp [changes, next_child, hp], ne⟩
    · obtain ⟨p,hp,ne⟩ := il (!b) hl
      exact ⟨p, by simp [changes, hp], ne⟩

/-- Explicit local reduction modulo two, so repeated Y or Z actions may be
    cancelled before or after counting crossings. -/
def reduced : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: rest => (a%2 + b%2 + reduced rest) % 2

theorem reduction (ps : List (Nat × Nat)) :
    reduced ps = crossings ps % 2 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [reduced, crossings, ih]
    omega

theorem shape_sign (t : Tree) (b : Bool) :
    reduced (changes t b) = depthSum t 0 % 2 := by
  rw [reduction, commutation_parity]

def balanced := fork (fork leaf leaf) (fork leaf leaf)
def nested := fork (fork (fork leaf leaf) leaf) leaf

theorem seven_customers :
    events balanced = 7 ∧ events nested = 7 ∧
    reduced (changes balanced true) = 1 ∧ reduced (changes nested true) = 0 := by
  decide

#print axioms two_orbits
#print axioms constant_flips
#print axioms decode_requests
#print axioms requests_decode
#print axioms calibrate
#print axioms ambiguity
#print axioms unequal_pair
#print axioms shape_sign
#print axioms seven_customers
end Distinctions.C19.Shape
