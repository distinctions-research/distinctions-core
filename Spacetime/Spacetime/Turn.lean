module

/-
Local certificate for palindrome turns. Positions count inward from B.
Payload entries give the original source index at each destination.
-/
public import Std

@[expose] public section

namespace Endpoint
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

abbrev W := List Nat
abbrev E := Nat × Nat × Nat
abbrev State := W × W

def val (xs : W) (i : Nat) := xs.getD i 99

def swap (ys : W) (i k : Nat) :=
  (ys.set i (val ys k)).set k (val ys i)

def palindrome (xs : W) (t : E) : Bool :=
  let (i,j,k) := t
  val xs i == val xs k && val xs i != val xs j

def legal (w leg : Nat) (x : W) (t : E) : Bool :=
  let (a,b,c) := t
  a < c && a != b && b != c && c < w && b < w &&
  a ≤ b + leg && b ≤ a + leg && b ≤ c + leg && c ≤ b + leg &&
  palindrome x t

def fire (s : State) (t : E) : State :=
  let (a,b,c) := t
  let x := s.1
  ((((x.set a (val x b)).set b (val x a)).set c (val x b)),swap s.2 a c)

def trace (s : State) : List E → List State
| [] => [s]
| h :: t => s :: trace (fire s h) t

def key (x : W) : W := x.map (fun a => x.eraseDups.idxOf a)

def noGrowth (x : W) : Bool :=
  let a := val x 0
  let b := val x 1
  let c := val x 2
  let d := val x 3
  let e := val x 4
  key (x.take 5) != [0,1,0,2,1] &&
  !(a == c && b != d && (e == b || e == d) && c != b && c != d && c != e)

/-- The two endpoint projections of an ordinary phase.
At A take p=1,...,w. At B take distance r=1,...,w and
subtract the common path-length residue mod 3. Larger values saturate. -/
def atA (w p : Nat) : W :=
  (List.range w).map (fun i =>
     if i == 0 then 1 else (i + (if i < p then 0 else if i == p then 1 else 2)) % 3)

def atB (w r : Nat) : W :=
  (List.range w).map (fun i =>
    (3*w - i + (if i < r then 2 else if i == r then 1 else 0)) % 3)

def fresh (keys : List W) (w : Nat) : Bool :=
  let tests := (List.range w).map (· + 1)
  tests.all fun i =>
    let a := key (atA w i)
    let b := key (atB w i)
    !keys.contains a &&
    noGrowth (atA w i) && noGrowth (atB w i) &&
    (if i == 2 then b == keys.head! else
     if i == 1 then b == keys.getLast! else !keys.contains b)

/-- Crossing windows are included. The next two sites are 20 or 01
in the incoming frame. With no veto every active native hop must occur
in the word and be incident to the present vertex. -/
def native (w : Nat) (x : W) (u v : E) : Bool :=
  let z := x ++ (if w == 6 then [2,0] else [0,1])
  (List.range (w-1)).all fun i =>
    let e := (i+1,i+2,i+3)
    !palindrome z e || e == u || e == v

def checkInternal (w : Nat) (mask : Bool) : List State → List E → Bool
| _ :: y :: ys, a :: b :: es =>
    (mask || native w y.1 a b) && checkInternal w mask (y :: ys) (b :: es)
| [_,_], [_] => true
| _,_ => false

def ok (w leg : Nat) (mask : Bool) (steps : List E) : Bool :=
  let s : State := ([0,1,0,2,0,1,2].take w,List.range w)
  let f : State := ([0,2,1,2,0,1,2].take w,[2,0,1,3,4,5,6].take w)
  let states := trace s steps
  let keys := states.map (fun u => key u.1)
  let pairs := states.zip steps
  (w == 6 || w == 7) &&
  states.getLast! == f &&
  (trace f steps.reverse) == states.reverse &&
  steps.length + 1 == states.length &&
  pairs.all (fun z => legal w leg z.1.1 z.2 &&
    fire (fire z.1 z.2) z.2 == z.1) &&
  states.all (fun u => noGrowth u.1 &&
    key (u.1.take 6) != [0,0,1,2,0,1] && key (u.1.take 6) != [0,1,0,1,2,0]) &&
  keys.eraseDups.length == keys.length &&
  fresh keys w && checkInternal w mask states steps

def eight : List E := [(0,3,4),(2,1,3),(2,4,3),(0,1,2),
  (1,0,3),(2,5,3),(3,5,4),(1,0,3)]

def ten : List E := [(1,3,5),(2,3,4),(0,2,3),(0,2,4),(5,4,6),
  (1,2,4),(1,2,3),(2,3,4),(5,4,6),(2,3,5)]

def twelve : List E := [(0,1,4),(1,0,2),(2,3,5),(1,2,3),(3,4,5),(2,4,5),
  (1,0,2),(3,2,4),(1,2,3),(2,1,4),(3,5,4),(0,1,4)]

def eighteen : List E := [(0,1,4),(0,3,5),(1,0,2),(1,3,5),(4,2,5),(3,1,4),
  (2,5,3),(1,0,2),(0,1,3),(2,1,3),(2,5,3),(0,3,1),(2,3,4),(1,2,3),(1,0,3),
  (2,5,3),(1,3,5),(2,3,5)]

def twentyTwo : List E := [(0,1,4),(4,3,5),(1,4,2),(1,3,5),(2,5,3),(1,4,2),
  (0,1,3),(1,2,4),(1,2,3),(2,3,4),(0,1,3),(2,5,3),(2,0,3),(3,1,4),
  (1,4,2),(2,0,3),(2,1,3),(0,1,2),(1,2,3),(4,3,5),(0,2,4),(2,3,5)]

theorem baseTurn : ok 6 3 true eight = true := by decide +kernel
theorem requiresVeto : ok 6 3 false eight = false := by decide +kernel
theorem shortLegs : ok 7 2 false ten = true := by decide +kernel
theorem singleLongEdge : ok 6 3 true twelve = true := by decide +kernel
theorem noVeto : ok 6 3 false eighteen = true := by decide +kernel
theorem fiveSiteIntervals : ok 6 3 false twentyTwo = true := by decide +kernel

#print axioms baseTurn
#print axioms requiresVeto
#print axioms shortLegs
#print axioms singleLongEdge
#print axioms noVeto
#print axioms fiveSiteIntervals
/-- In the common frame phi p has a single displaced division between the
two periodic tails. This statement has no upper bound on the path size. -/
def phi (p i : Nat) : Nat :=
  if i = 0 then 1
  else if i < p then i % 3
  else if i = p then (i+1) % 3
  else (i+2) % 3

theorem ordinary_active {p i : Nat} (hi : 1 ≤ i) :
    (phi p i = phi p (i+2) ∧ phi p i ≠ phi p (i+1)) ↔
    (i = p ∨ i+2 = p) := by
  unfold phi
  repeat' first | omega | split

def atWindow (x : Nat → Nat) (p i : Nat) :=
  if i = p then x (p+1)
  else if i = p+1 then x p
  else if i = p+2 then x (p+1)
  else x i

theorem ordinary_advance {p : Nat} (hp : 1 ≤ p) (i : Nat) :
    atWindow (phi p) p i = phi (p+2) i := by
  unfold atWindow phi
  repeat' first | omega | split

theorem ordinary_backtrack {p : Nat} (hp : 1 ≤ p) (i : Nat) :
    atWindow (phi (p+2)) p i = phi p i := by
  unfold atWindow phi
  repeat' first | omega | split

theorem uniquePhase {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : p ≠ q) : phi p (min p q) ≠ phi q (min p q) := by
  cases Nat.lt_or_gt_of_ne h with
  | inl hlt =>
      rw [Nat.min_eq_left (by omega)]
      unfold phi
      repeat' first | omega | split
  | inr hgt =>
      rw [Nat.min_eq_right (by omega)]
      unfold phi
      repeat' first | omega | split

/-- A symmetric guard on a partially defined involution cannot create an
incoming edge from an untested state. This lemma is independent of the
word, jobs and alphabet. -/
theorem reversibleGuard {α : Type} (move : α → α)
    (reverse : ∀ x, move (move x) = x) (allow : α → α → Prop)
    (symm : ∀ x y, allow x y → allow y x) (x y : α) :
    (move x = y ∧ allow x y) ↔ (move y = x ∧ allow y x) := by
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨reverse x,symm _ _ h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨reverse y,symm _ _ h⟩

#print axioms ordinary_active
#print axioms ordinary_advance
#print axioms ordinary_backtrack
#print axioms uniquePhase
#print axioms reversibleGuard
/-- Six extra contact types suffice. Every gate reads at most six names.
These predicates are invariant when the two values of the acted-on triple
are interchanged. The unchanged native windows are checked in shortLegs. -/
def extras : List E := [(1,3,5),(0,2,3),(0,2,4),(5,4,6),(1,2,4),(2,3,5)]

def short (x : W) (e : E) : Bool :=
  let a := val x 0
  let b := val x 1
  let c := val x 2
  let d := val x 3
  let f := val x 5
  let g := val x 6
  palindrome x e &&
  match e with
  | (1,3,5) => a == c
  | (0,2,3) => f == g
  | (0,2,4) => d == a || d == c
  | (5,4,6) => (b == c) != (c == d)
  | (1,2,4) => d == b || d == c
  | (2,3,5) => a != b && a != c && a != d
  | _ => false

def shortEdges (x : W) := extras.filter (short x)

def shortOK : Bool :=
  let start : State := ([0,1,0,2,0,1,2],List.range 7)
  let route := trace start ten
  let visits := (List.range 11).all fun i =>
      let x := (route.getD i start).1
      let wanted := extras.filter fun t =>
        (i != 0 && ten.getD (i-1) (9,9,9) == t) || ten.getD i (9,9,9) == t
      shortEdges x == wanted
  let ordinary := (List.range 7).all fun j =>
    let i := j+1
    (shortEdges (atA 7 i)).isEmpty &&
    shortEdges (atB 7 i) ==
     (if i == 1 then [(2,3,5)] else if i == 2 then [(1,3,5)] else [])
  let other := (List.range 3).all fun z =>
    (shortEdges [1,1,2,0,1,2,z]).isEmpty
  visits && ordinary && other && (shortEdges [1,0,1,2,0,1,2]).isEmpty

theorem replacementGuards : shortOK = true := by decide +kernel
#print axioms replacementGuards

theorem invariantGuard (a b c d e f g : Nat) (t : E) (ht : t ∈ extras)
    (h : palindrome [a,b,c,d,e,f,g] t = true) :
    short (fire ([a,b,c,d,e,f,g],[]) t).1 t = short [a,b,c,d,e,f,g] t := by
  simp [extras] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [palindrome,short,fire,val,List.getD] at h ⊢ <;>
    obtain ⟨x,y⟩ := h <;> subst_vars <;>
    simp_all [bne_comm, Bool.or_comm, Bool.and_comm, Bool.and_left_comm]

#print axioms invariantGuard

/-- Succession extension guards on the closed receipt sector. -/
def guardLead (x : W) (e : E) : Bool :=
  let a := val x 0
  let b := val x 1
  let c := val x 2
  let d := val x 3
  let f := val x 5
  let g := val x 6
  palindrome x e &&
  match e with
  | (1,3,5) => a == c && a == val x 4
  | (0,2,3) => f == g
  | (0,2,4) => d == a || d == c
  | (5,4,6) => (b == c) != (c == d)
  | (1,2,4) => (d == b || d == c) && a == f
  | (2,3,5) => a != b && a != c && a != d
  | _ => false

def guardLeadEdges (x : W) := extras.filter (guardLead x)

def guardLeadOK : Bool :=
  let start : State := ([0,1,0,2,0,1,2],List.range 7)
  let route := trace start ten
  let visits := (List.range 11).all fun i =>
      let x := (route.getD i start).1
      let wanted := extras.filter fun t =>
        (i != 0 && ten.getD (i-1) (9,9,9) == t) || ten.getD i (9,9,9) == t
      guardLeadEdges x == wanted
  let ordinary := (List.range 7).all fun j =>
    let i := j+1
    (guardLeadEdges (atA 7 i)).isEmpty &&
    guardLeadEdges (atB 7 i) ==
     (if i == 1 then [(2,3,5)] else if i == 2 then [(1,3,5)] else [])
  let other := (List.range 3).all fun z =>
    (guardLeadEdges [1,1,2,0,1,2,z]).isEmpty
  visits && ordinary && other && (guardLeadEdges [1,0,1,2,0,1,2]).isEmpty

theorem receiptGuards : guardLeadOK = true := by decide +kernel
#print axioms receiptGuards

theorem receiptInvariant (a b c d e f g : Nat) (t : E) (ht : t ∈ extras)
    (h : palindrome [a,b,c,d,e,f,g] t = true) :
    guardLead (fire ([a,b,c,d,e,f,g],[]) t).1 t = guardLead [a,b,c,d,e,f,g] t := by
  simp [extras] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [palindrome,guardLead,fire,val,List.getD] at h ⊢ <;>
    obtain ⟨x,y⟩ := h <;> subst_vars <;>
    simp_all [bne_comm, Bool.or_comm, Bool.and_comm, Bool.and_left_comm]

#print axioms receiptInvariant

theorem receiptLeaks :
    shortEdges [0,1,0,0,1,2,0] = [(1,2,4)] ∧
    shortEdges [0,1,0,2,1,1,2] = [(1,3,5)] ∧
    guardLeadEdges [0,1,0,0,1,2,0] = [] ∧
    guardLeadEdges [0,1,0,2,1,1,2] = [] ∧
    guardLeadEdges [0,1,0,2,1,0,2] = [] := by decide +kernel
#print axioms receiptLeaks
end Endpoint
