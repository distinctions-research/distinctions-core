module

public import Std

@[expose] public section

/-!
The real signed exchange on three physical bits and a three-state port.
Two values of the last Boolean encode opposite coefficients of a single basis
element. They do not enlarge the physical basis.
-/

namespace ReturnHome.Rolling14

open Lean.Grind

set_option maxHeartbeats 2000000

abbrev Port := Fin 3
abbrev Bits := Bool × Bool × Bool
abbrev Basis := Port × Bits
abbrev Signed := Basis × Bool

/-- Swap the ordered pair (j,j+1) with a minus on input 10.
Advance the port. The order on the third edge is (2,0). -/
def V : Signed → Signed
  | ((j, a, b, c), s) =>
    if j = 0 then ((1, b, a, c), s ^^ (a && !b))
    else if j = 1 then ((2, a, c, b), s ^^ (b && !c))
    else ((0, c, b, a), s ^^ (c && !a))

/-- Read the preceding edge's sign on output 01. -/
def back : Signed → Signed
  | ((j, a, b, c), s) =>
    if j = 1 then ((0, b, a, c), s ^^ (b && !a))
    else if j = 2 then ((1, a, c, b), s ^^ (c && !b))
    else ((2, c, b, a), s ^^ (a && !c))

def XR : Signed → Signed
  | ((j, a, b, c), s) => ((j+1, c, a, b), s)

def steps {α : Type} (f : α → α) : Nat → α → α
  | 0 => id
  | n+1 => fun x => f (steps f n x)

theorem inverse : ∀ x : Signed, back (V x) = x ∧ V (back x) = x := by
  simp only [Prod.forall]
  decide

theorem step_signed :
    ∀ q : Basis, V (q, true) = ((V (q, false)).1, !(V (q, false)).2) ∧
      back (q, true) = ((back (q, false)).1, !(back (q, false)).2) := by
  simp only [Prod.forall]
  decide

/-- Includes cancellation of all four exchange signs. -/
theorem fourth : ∀ x : Signed, steps V 4 x = XR x := by
  simp only [Prod.forall]
  decide

theorem compose_steps {α : Type} (f : α → α) (n k : Nat) (x : α) :
    steps f (n+k) x = steps f k (steps f n x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg f ih

theorem twelfth (x : Signed) : steps V 12 x = x := by
  rw [show 12 = 4 + 4 + 4 by rfl, compose_steps, compose_steps]
  rw [fourth, fourth, fourth]
  exact (show ∀ y : Signed, XR (XR (XR y)) = y by simp only [Prod.forall]; decide) x

/-- A signed column attaining the full period. -/
theorem exact_order :
    ∀ k : Fin 11, steps V (k.val + 1) ((0,true,false,true),false) ≠
      ((0,true,false,true),false) := by decide

variable {K : Type} [AddCommGroup K]

abbrev Ket (K : Type) := Basis → K

def read (a : Ket K) (x : Signed) : K := if x.2 then -a x.1 else a x.1

/-- Forward signed permutation of amplitudes by inverse lookup. -/
def roll (a : Ket K) (q : Basis) : K := read a (back (q,false))

def unroll (a : Ket K) (q : Basis) : K := read a (V (q,false))

def tensorXR (a : Ket K) : Ket K
  | (j,x,y,z) => a (j-1,y,z,x)

theorem flip_sign (a : Ket K) (x : Signed) : read a (x.1,!x.2) = -read a x := by
  rcases x with ⟨q, s⟩
  cases s <;> simp [read, AddCommGroup.neg_neg]

theorem read_roll (a : Ket K) (x : Signed) : read (roll a) x = read a (back x) := by
  rcases x with ⟨q, s⟩
  cases s
  · rfl
  · rw [(step_signed q).2, flip_sign]
    rfl

theorem read_unroll (a : Ket K) (x : Signed) : read (unroll a) x = read a (V x) := by
  rcases x with ⟨q, s⟩
  cases s
  · rfl
  · rw [(step_signed q).1, flip_sign]
    rfl

theorem inverse_amplitudes (a : Ket K) : unroll (roll a) = a ∧ roll (unroll a) = a := by
  constructor
  · funext q
    unfold unroll
    rw [read_roll, (inverse _).1]
    rfl
  · funext q
    unfold roll
    rw [read_unroll, (inverse _).2]
    rfl

theorem shifted_read (a : Ket K) (n : Nat) (x : Signed) :
    read (steps roll n a) (steps V n x) = read a x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change read (roll (steps roll n a)) (V (steps V n x)) = _
    rw [read_roll, (inverse _).1]
    exact ih

/-- Equality of all 24 output amplitudes for arbitrary inputs. -/
theorem fourth_amplitudes (a : Ket K) : steps roll 4 a = tensorXR a := by
  funext ⟨j,x,y,z⟩
  have h := shifted_read a 4 ((j-1,y,z,x),false)
  rw [fourth] at h
  have ja : j-1+1=j := (show ∀ i : Port, i-1+1=i by decide) j
  simp only [XR, ja] at h
  exact h

theorem twelfth_amplitudes (a : Ket K) : steps roll 12 a = a := by
  funext q
  have h := shifted_read a 12 (q,false)
  rw [twelfth] at h
  exact h

#print axioms compose_steps
#print axioms inverse
#print axioms step_signed
#print axioms fourth
#print axioms twelfth
#print axioms exact_order
#print axioms flip_sign
#print axioms read_roll
#print axioms read_unroll
#print axioms inverse_amplitudes
#print axioms shifted_read
#print axioms fourth_amplitudes
#print axioms twelfth_amplitudes

end ReturnHome.Rolling14
