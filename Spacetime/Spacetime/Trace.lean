module

public import Std

@[expose] public section

/-!
# A complete one-site trace for a reversible two-input rule

At site i and time t the local pair (v,w) is sent to (D v w,v).
The first output stays at i and the second travels to i-1.
This file treats an unfolded sequence of columns. An N-ring is the special
case of an N-periodic launch. Only the second input needs to be recoverable
given the first input and the first output.

The trace consists of the first word at column zero at times 0,...,2N-1.
A trace is mathematically available information. No apparatus for storing
or inverting it is part of the dynamics.
-/

namespace ReturnHome.Trace

variable {X : Type} {D : X → X → X}

/-- An arbitrary orbit of the local rule, indexed by column then time. -/
structure Orbit (D : X → X → X) where
  v : Nat → Nat → X
  w : Nat → Nat → X
  step : ∀ i t, v i (t+1) = D (v i t) (w i t)
  feed : ∀ i t, w i (t+1) = v (i+1) t

theorem column_agreement (inj : ∀ v, Function.Injective (D v))
    (a b : Orbit D) (L : Nat) (same : ∀ t, t < L → a.v 0 t = b.v 0 t)
    (i t : Nat) (h : 2*i+t < L) : a.v i t = b.v i t := by
  induction i generalizing t with
  | zero => exact same t (by omega)
  | succ i ih =>
    rw [← a.feed, ← b.feed]
    apply inj (a.v i (t+1))
    rw [← a.step, ih (t+1) (by omega), ← b.step, ih (t+1+1) (by omega)]

/-- The 2N-letter trace determines both initial words at all first N sites. -/
theorem trace_injective (inj : ∀ v, Function.Injective (D v))
    (a b : Orbit D) (N : Nat) (same : ∀ t, t < 2*N → a.v 0 t = b.v 0 t)
    (i : Nat) (hi : i < N) : (a.v i 0, a.w i 0) = (b.v i 0, b.w i 0) := by
  have c := column_agreement inj a b (2*N) same i
  have z := c 0 (by omega)
  refine Prod.ext z ?_
  change a.w i 0 = b.w i 0
  apply inj (a.v i 0)
  rw [← a.step, z, ← b.step, c 1 (by omega)]

/-- Undo the second argument of D to obtain the next column's trace. -/
def peel (E : X → X → X) (s : Nat → X) : Nat → Nat → X
  | 0, t => s t
  | i+1, t => E (peel E s i (t+1)) (peel E s i (t+2))

def recover (E : X → X → X) (s : Nat → X) (i : Nat) : X × X :=
  (peel E s i 0, E (peel E s i 0) (peel E s i 1))

theorem peel_correct (E : X → X → X) (left : ∀ v w, E v (D v w) = w)
    (a : Orbit D) (s : Nat → X) (L : Nat) (same : ∀ t, t < L → s t = a.v 0 t)
    (i t : Nat) (h : 2*i+t < L) : peel E s i t = a.v i t := by
  induction i generalizing t with
  | zero => exact same t (by omega)
  | succ i ih =>
    rw [peel, ih (t+1) (by omega), ih (t+2) (by omega), a.step i (t+1), left, a.feed]

/-- Any extension of the observed prefix reconstructs the same initial data. -/
theorem recover_correct (E : X → X → X) (left : ∀ v w, E v (D v w) = w)
    (a : Orbit D) (s : Nat → X) (N : Nat) (same : ∀ t, t < 2*N → s t = a.v 0 t)
    (i : Nat) (hi : i < N) : recover E s i = (a.v i 0, a.w i 0) := by
  have c := peel_correct E left a s (2*N) same i
  rw [recover, c 0 (by omega), c 1 (by omega), a.step i 0, left]

def run (D : X → X → X) (initial : Nat → X × X) : Nat → Nat → X × X
  | 0, i => initial i
  | t+1, i =>
    let a := run D initial t i
    (D a.1 a.2, (run D initial t (i+1)).1)

def orbit (D : X → X → X) (initial : Nat → X × X) : Orbit D where
  v i t := (run D initial t i).1
  w i t := (run D initial t i).2
  step _ _ := rfl
  feed _ _ := rfl

/-- On the full half-line, the inverse construction realizes every trace. -/
theorem full_trace (E : X → X → X) (right : ∀ v y, D v (E v y) = y)
    (s : Nat → X) (t i : Nat) :
    run D (recover E s) t i =
      (peel E s i t, E (peel E s i t) (peel E s i (t+1))) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run, ih, right, peel]

/-- Finite dependence allows the first N recovered sites to be wrapped into a ring. -/
theorem triangular (a b : Orbit D) (N : Nat)
    (same : ∀ i, i < N → (a.v i 0, a.w i 0) = (b.v i 0, b.w i 0))
    (t i : Nat) :
    (2*i+t < 2*N → a.v i t = b.v i t) ∧
    (2*i+t+1 < 2*N → a.w i t = b.w i t) := by
  induction t generalizing i with
  | zero =>
    exact ⟨fun _ => congrArg Prod.fst (same i (by omega)),
      fun _ => congrArg Prod.snd (same i (by omega))⟩
  | succ t ih =>
    constructor
    · intro h
      rw [a.step, b.step, (ih i).1 (by omega), (ih i).2 (by omega)]
    · intro h
      rw [a.feed, b.feed, (ih (i+1)).1 (by omega)]

def ring (D : X → X → X) (N : Nat) (initial : Nat → X × X) : Orbit D :=
  orbit D (fun i => initial (i % N))

/-- A recovered N-periodic launch realizes any prescribed prefix of length 2N. -/
theorem ring_surjective (E : X → X → X) (right : ∀ v y, D v (E v y) = y)
    (s : Nat → X) (N t : Nat) (h : t < 2*N) :
    (ring D N (recover E s)).v 0 t = s t := by
  let a := ring D N (recover E s)
  let b := orbit D (recover E s)
  have eq : ∀ i, i < N → (a.v i 0, a.w i 0) = (b.v i 0, b.w i 0) := by
    intro i hi
    change recover E s (i % N) = recover E s i
    rw [Nat.mod_eq_of_lt hi]
  have c := (triangular a b N eq t 0).1 (by omega)
  change a.v 0 t = s t
  rw [c]
  change (run D (recover E s) t 0).1 = s t
  rw [full_trace E right]
  rfl

#print axioms trace_injective
#print axioms recover_correct
#print axioms ring_surjective

end ReturnHome.Trace
