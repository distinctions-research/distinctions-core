module

public import Std

@[expose] public section

/-!
Finite certificates for anonymous observations after a single erasure.
Charges are representatives 1 through 10 modulo 11. Frames and positions
are zero-based. A phase is a pair (frame, lost position). The path
relation is reversible when interpreting the observations. The orientation
in 'next' serves only to enumerate each path once.
-/
namespace Receivers
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

abbrev Phase := Nat × Nat
abbrev Pair := Nat × Nat

def neg (s : Nat) := 11 - s

def basic : List (List Nat) :=
  [[1,10,2,6,3], [1,4,2,7,8], [4,5,2,8,3], [4,1,2,9,6]]

def frames : List (List Nat) := basic ++ basic.map (List.map neg)
def charges : List Nat := [1,2,3,4,5,6,7,8,9,10]
def phases : List Phase :=
  (List.range 8).flatMap fun i => (List.range 5).map (fun j => (i,j))

def frame (p : Phase) : List Nat := frames[p.1]?.getD []
def loss (p : Phase) : Nat := (frame p)[p.2]?.getD 0
def obs (p : Phase) : List Nat := (frame p).eraseIdx p.2
def recover (xs : List Nat) := (11 - xs.sum % 11) % 11

theorem sums : frames.length = 8 ∧
    (frames.map List.sum) = [22,22,22,22,33,33,33,33] ∧
    (frames.all fun w => w.length == 5 && w.all charges.contains &&
      w.sum % 11 == 0 && decide w.Nodup) = true := by decide +kernel

theorem recoveryTable : phases.length = 40 ∧
    (phases.all fun p => (obs p).length == 4 && charges.contains (loss p)
      && recover (obs p) == loss p) = true := by decide +kernel

theorem recovery (p : Phase) (hp : p ∈ phases) : recover (obs p) = loss p := by
  have h := List.all_eq_true.mp recoveryTable.2 p hp
  exact eq_of_beq (Bool.and_eq_true_iff.mp h).2

-- No two of the forty survivor sets coincide. Use a bit mask rather than
-- ordering by the recipient's arbitrary enumeration of the four sightings.
def mask (w : List Nat) := w.foldl (fun a x => a ||| 2^x) (0 : Nat)
theorem uniqueMasks : (phases.map (fun p => mask (obs p))).Nodup := by
  decide +kernel

def next (p : Phase) : Option Phase :=
  let i := p.1
  let j := p.2
  let blocked := if i % 2 == 0 then [3,1,4] else [3,0,2]
  if blocked.contains j then none
  else some (i / 4 * 4 + (i+1) % 4, (j+5-i%2) % 5)

def starts : List Phase := phases.filter (fun p => !(phases.filterMap next).contains p)
def path (p : Phase) : List Phase :=
  match next p with
  | none => [p]
  | some q => match next q with
    | none => [p,q]
    | some r => [p,q,r]
def components := starts.map path

def pathOK : List Phase → Bool
  | [] => false
  | [x] => next x == none
  | x::y::xs => next x == some y && loss x == loss y && pathOK (y::xs)

-- The list covers all phases once. Every possible forward edge is listed,
-- including the check that no terminal has an additional continuation.
theorem decomposition : components.length = 24 ∧
    components.flatten.length = 40 ∧ components.flatten.Nodup ∧
    (phases.all components.flatten.contains) = true ∧
    components.all pathOK = true := by decide +kernel

def support (p : Phase) : List Nat := (path p).flatMap obs
def admits (p : Phase) (word : List Nat) := ∀ x ∈ word, x ∈ support p

-- Under free reversal, seeing one charge at a time allows every word
-- over the component support. No transition count or timing is observed.
theorem singletonWitness :
    (0,1) ∈ starts ∧ (1,1) ∈ starts ∧
    path (0,1) = [(0,1)] ∧ path (1,1) = [(1,1),(2,0),(3,0)] ∧
    loss (0,1) = 10 ∧ loss (1,1) = 4 ∧
    ((support (0,1)).all (support (1,1)).contains) = true := by decide +kernel

theorem singletonObstruction (word : List Nat) :
    admits (0,1) word → admits (1,1) word := by
  intro h x hx
  have sub := singletonWitness.2.2.2.2.2.2
  exact List.contains_iff_mem.mp (List.all_eq_true.mp sub x (h x hx))

def small : Nat → List Pair × List Pair
  | 1 => ([(2,3),(5,8)], [(9,10),(6,10)])
  | 2 => ([(1,6),(5,7)], [(9,10),(4,8)])
  | 3 => ([(4,10),(4,5),(1,10)], [(6,7),(2,6),(2,8)])
  | 4 => ([(1,6),(3,7)], [(9,10),(2,8)])
  | 5 => ([(2,4),(1,10)], [(7,9),(3,8)])
  | _ => ([],[])

def reverseCharge (p : Pair) : Pair := (neg p.2, neg p.1)
def guards (s : Nat) : List Pair × List Pair :=
  if s ≤ 5 then small s
  else let z := small (neg s)
       (z.1.map reverseCharge,z.2.map reverseCharge)

-- Within a pair both charges must appear at one phase. The first guard
-- and second guard may however be witnessed at different phases.
def together (p : Phase) (ab : Pair) : Bool :=
  (obs p).contains ab.1 && (obs p).contains ab.2

def seen (p : Phase) (g : List Pair) : Bool :=
  (path p).any fun q => g.any (together q)

def accepts (p : Phase) (s : Nat) : Bool :=
  seen p (guards s).1 && seen p (guards s).2

theorem pairTable :
    (starts.all fun p => charges.all fun s =>
      accepts p s == (loss p == s)) = true := by decide +kernel

theorem pairGuards (p : Phase) (hp : p ∈ starts) (s : Nat) (hs : s ∈ charges) :
    (seen p (guards s).1 = true ∧ seen p (guards s).2 = true) ↔ loss p = s := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp pairTable p hp) s hs
  have e : accepts p s = (loss p == s) := eq_of_beq h
  rw [← Bool.and_eq_true_iff]
  change accepts p s = true ↔ loss p = s
  rw [e]
  exact beq_iff_eq

theorem seen_iff (p : Phase) (g : List Pair) :
    seen p g = true ↔ ∃ q ∈ path p, ∃ ab ∈ g, ab.1 ∈ obs q ∧ ab.2 ∈ obs q := by
  simp [seen, together, List.any_eq_true]

theorem pairEvidence (p : Phase) (hp : p ∈ starts) (s : Nat) (hs : s ∈ charges) :
    ((∃ q ∈ path p, ∃ ab ∈ (guards s).1, ab.1 ∈ obs q ∧ ab.2 ∈ obs q) ∧
     (∃ r ∈ path p, ∃ cd ∈ (guards s).2, cd.1 ∈ obs r ∧ cd.2 ∈ obs r)) ↔
       loss p = s := by
  rw [← seen_iff, ← seen_iff]
  exact pairGuards p hp s hs

end Receivers
#print axioms Receivers.sums
#print axioms Receivers.recovery
#print axioms Receivers.uniqueMasks
#print axioms Receivers.decomposition
#print axioms Receivers.singletonWitness
#print axioms Receivers.singletonObstruction
#print axioms Receivers.pairGuards
#print axioms Receivers.pairEvidence
