module

public import Std

@[expose] public section

/-!
A monomial gate is represented exactly on the eight basis vectors.
The Nat entry of its output encodes the phase i^n, reduced modulo 4.
The trace witness is evaluated on the corresponding basis labels only.
-/
namespace G21

structure Job where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq, Repr

abbrev Gate := Job → Nat × Job

def sign (x : Bool) : Int := if x then -1 else 1
def minus (x : Bool) : Nat := if x then 2 else 0
def comp (g f : Gate) : Gate := fun j =>
  let (u,k) := f j
  let (v,l) := g k
  ((u+v)%4, l)
def neg (f : Gate) : Gate := fun j => (((f j).1+2)%4, (f j).2)
def ident : Gate := fun j => (0,j)

-- F = SWAP_AB CZ_AB, R = Y_A X_B.
def F : Gate := fun j => (minus (j.a && j.b), ⟨j.b,j.a,j.c⟩)
def R : Gate := fun j => (1 + minus j.a, ⟨!j.a,!j.b,j.c⟩)

-- V = conditional X_C if B is zero, Z_C if B is one. T = Y_C.
def V : Gate := fun j =>
  (minus (j.b && j.c), ⟨j.a,j.b,!(j.b ^^ j.c)⟩)
def T : Gate := fun j => (1 + minus j.c, {j with c := !j.c})

-- Individually modified gates
def cz : Gate := fun j => (minus (j.a && j.b), j)
def noX : Gate := fun j => (minus (j.b && j.c), j)
def alwaysX : Gate := fun j => (0,{j with c := !j.c})
def flipB : Gate := fun j => (0,{j with b := !j.b})

macro "eachJob" : tactic =>
  `(tactic| (intro j; cases j with | mk a b c => cases a <;> cases b <;> cases c <;> decide))

theorem gates_involutive : ∀ j,
    comp F F j = ident j ∧ comp R R j = ident j ∧
    comp V V j = ident j ∧ comp T T j = ident j := by eachJob

theorem both_minus : ∀ j,
    comp R (comp F R) j = neg F j ∧
    comp T (comp V T) j = neg V j := by eachJob

-- The two alternatives in each difference cancel precisely on these inputs.
theorem shut_if_swap_deleted : ∀ j,
    (comp R (comp cz R) j = cz j ↔ j.a ≠ j.b) ∧
    (comp R (comp cz R) j = neg cz j ↔ j.a = j.b) := by eachJob

theorem shut_if_X_deleted : ∀ j,
    (comp T (comp noX T) j = noX j ↔ j.b = false) ∧
    (comp T (comp noX T) j = neg noX j ↔ j.b = true) := by eachJob

theorem constant_preserves_minus : ∀ j,
    comp T (comp alwaysX T) j = neg alwaysX j := by eachJob

def forward := comp V F
def reverse := comp F V
def intervention := comp V (comp flipB F)

theorem undo : ∀ j,
    comp forward reverse j = ident j ∧ comp reverse forward j = ident j := by eachJob

theorem reader_independence : ∀ j,
    (V (flipB j).2).2.c = !((V j).2.c) ∧
    (V {j with a := !j.a}).2.c = (V j).2.c := by eachJob

theorem forward_label : ∀ j,
    (forward j).2.b = j.a ∧
    sign (forward j).2.c = -sign j.a * sign j.c := by eachJob

def witness (g : Gate) (j : Job) : Int :=
  -sign j.a * sign j.c * sign (g j).2.c

theorem pointwise_response : ∀ j,
    witness forward j = 1 ∧ witness intervention j = -1 ∧
    witness reverse j = sign j.a * sign j.b := by eachJob

def trace8 (g : Gate) : Int :=
  witness g ⟨false,false,false⟩ + witness g ⟨false,false,true⟩ +
  witness g ⟨false,true,false⟩ + witness g ⟨false,true,true⟩ +
  witness g ⟨true,false,false⟩ + witness g ⟨true,false,true⟩ +
  witness g ⟨true,true,false⟩ + witness g ⟨true,true,true⟩

theorem traces :
    trace8 forward = 8 ∧ trace8 intervention = -8 ∧
    trace8 reverse = 0 ∧ trace8 ident = 0 ∧ trace8 F = 0 ∧ trace8 V = 0 ∧
    trace8 (comp V cz) = 0 ∧ trace8 (comp noX F) = 0 ∧
    trace8 (comp alwaysX F) = 0 := by decide

-- For a mixture of endpoint orders with job-independent weights.
-- Integer counts include exact rational probabilities after common scaling.
theorem isolate (p q r s t : Int) :
    p * trace8 forward + q * trace8 reverse + r * trace8 ident +
    s * trace8 F + t * trace8 V = p * 8 := by
  have ⟨hf,_,hr,hi,ha,hb,_⟩ := traces
  simp [hf,hr,hi,ha,hb]

-- The endpoint test for a neighbouring link changes at exactly two edges.
def touch (x j : Int) : Bool := decide (x = j ∨ x = j+1)
theorem boundary (x j : Int) :
    touch (x+1) j ≠ touch x j ↔ x = j-1 ∨ x = j+1 := by
  simp only [touch, ne_eq, decide_eq_decide]
  omega

#print axioms gates_involutive
#print axioms both_minus
#print axioms shut_if_swap_deleted
#print axioms shut_if_X_deleted
#print axioms constant_preserves_minus
#print axioms undo
#print axioms reader_independence
#print axioms forward_label
#print axioms pointwise_response
#print axioms traces
#print axioms isolate
#print axioms boundary

/-!
Payload extension.  When B is false, V also exchanges two occupied jobs.
Moving a Pauli through the gate gives a pointwise identity on all 32 inputs
including the phase.  The first and second payload slots are p and q.
-/
structure Full where
  abc : Job
  p : Bool
  q : Bool
  deriving DecidableEq

abbrev Ext := Full → Nat × Full

def chain (g f : Ext) : Ext := fun j =>
  let (u,k) := f j
  let (v,l) := g k
  ((u+v)%4, l)

def first : Ext := fun j =>
  let (n,k) := F j.abc
  (n, {j with abc := k})

def second : Ext := fun j =>
  let (n,k) := V j.abc
  (n, if j.abc.b then {j with abc := k} else ⟨k,j.q,j.p⟩)

inductive Axis where
  | X | Y | Z
  deriving DecidableEq

def sigma (l : Axis) (atQ : Bool) : Ext := fun j =>
  let b := if atQ then j.q else j.p
  let phase := match l with
    | .X => 0
    | .Y => 1 + minus b
    | .Z => minus b
  let val := if l == .Z then b else !b
  (phase, if atQ then {j with q := val} else {j with p := val})

-- For forward order, the final observable at q pulls back to the same
-- Pauli at p for initial a = false, at q otherwise. In reverse it uses b.
theorem route_paulis : ∀ l j,
    chain (sigma l true) (chain second first) j =
      chain (chain second first) (sigma l j.abc.a) j ∧
    chain (sigma l true) (chain first second) j =
      chain (chain first second) (sigma l j.abc.b) j := by
  intro l j
  cases j with
  | mk abc p q =>
    cases abc with
    | mk a b c =>
      cases l <;> cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> decide

-- Once the Pauli route is known, the normalized payload trace selects p.
-- trace(sigma_p sigma_p)/4 = 1 and trace(sigma_p sigma_q)/4 = 0.
def selectsP (atQ : Bool) : Int := if atQ then 0 else 1
def signedRoute (choice : Bool → Bool → Bool) : Int :=
  sign false * (selectsP (choice false false) + selectsP (choice false true)) +
  sign true * (selectsP (choice true false) + selectsP (choice true true))

theorem route_counts :
    signedRoute (fun a _ => a) = 2 ∧
    signedRoute (fun _ b => b) = 0 ∧
    signedRoute (fun _ _ => true) = 0 ∧
    signedRoute (fun _ _ => false) = 0 := by decide

#print axioms route_paulis
#print axioms route_counts

-- In the payload extension the cancellation criterion is unchanged.
def noXFull : Ext := fun j =>
  let (n,k) := noX j.abc
  (n, if j.abc.b then {j with abc := k} else ⟨k,j.q,j.p⟩)
def armC : Ext := fun j =>
  let (n,k) := T j.abc
  (n, {j with abc := k})
def extNeg (f : Ext) : Ext := fun j => (((f j).1+2)%4, (f j).2)

theorem payload_signs : ∀ j,
    chain armC (chain second armC) j = extNeg second j ∧
    (chain armC (chain noXFull armC) j = noXFull j ↔ j.abc.b = false) ∧
    (chain armC (chain noXFull armC) j = extNeg noXFull j ↔ j.abc.b = true) := by
  intro j
  cases j with
  | mk abc p q =>
    cases abc with
    | mk a b c =>
      cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> decide

def unequal (j : Job) := j.a != j.b
def bothZero (j : Job) := !j.a && !j.b

theorem blocking_sectors : ∀ j,
    unequal (cz j).2 = unequal j ∧ unequal (V j).2 = unequal j ∧
    bothZero (F j).2 = bothZero j ∧ bothZero (noX j).2 = bothZero j ∧
    (bothZero j = true → comp T (comp noX T) j = noX j) := by eachJob

#print axioms payload_signs
#print axioms blocking_sectors
end G21
