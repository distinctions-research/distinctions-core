module

public import Std

@[expose] public section

/-!
# A fixed target operation from five unprepared four-name guards

The primitive interface is a three-cycle on three of the four target
positions, guarded by equality on two other, unchanged positions.
The proof of that primitive from six encounters is separate. Here
a word is written in composition order, so the rightmost call acts first.
-/

namespace Unprepared

abbrev Pos := Fin 5
abbrev Wire := Fin 4
abbrev Guards := Pos → Fin 4
abbrev Edge := Pos × Pos

def edges : List Edge :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

/-- For each four-element subset there are three matchings.
Orient each edge increasingly and put the least endpoint first. -/
def matchings : List (Edge × Edge) :=
  [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)),
   ((0,1),(2,4)), ((0,2),(1,4)), ((0,4),(1,2)),
   ((0,1),(3,4)), ((0,3),(1,4)), ((0,4),(1,3)),
   ((0,2),(3,4)), ((0,3),(2,4)), ((0,4),(2,3)),
   ((1,2),(3,4)), ((1,3),(2,4)), ((1,4),(2,3))]

theorem enumeration :
    edges.length = 10 ∧ matchings.length = 15 ∧ edges.Nodup ∧ matchings.Nodup ∧
    (∀ i j : Pos, (i,j) ∈ edges ↔ i < j) ∧
    (∀ i j k l : Pos, ((i,j),(k,l)) ∈ matchings ↔
      i < j ∧ k < l ∧ i < k ∧ j ≠ k ∧ j ≠ l) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- All controls refer to the original guard positions. -/
inductive Test where
  | single (e : Edge)
  | both (e f : Edge)

def tests : List Test :=
  edges.map Test.single ++ matchings.map (fun ef => Test.both ef.1 ef.2)

def eqAt (g : Guards) (e : Edge) : Bool := g e.1 == g e.2

def fires (g : Guards) : Test → Bool
  | .single e => eqAt g e
  | .both e f => eqAt g e && eqAt g f

def five (a b c d e : Fin 4) : Guards
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

set_option maxHeartbeats 4000000 in
theorem odd_table : ∀ a b c d e : Fin 4,
    tests.countP (fires (five a b c d e)) % 2 = 1 := by
  decide +kernel

theorem odd (g : Guards) : tests.countP (fires g) % 2 = 1 := by
  have h : five (g 0) (g 1) (g 2) (g 3) (g 4) = g := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  rw [← h]
  exact odd_table _ _ _ _ _


/-- V = (0 2)(1 3). -/
def V : Wire → Wire
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1

theorem involution : ∀ x : Wire, V (V x) = x := by decide +kernel

/-- A single primitive is guarded by just one equality. -/
structure Call where
  edge : Edge
  a : Wire
  b : Wire
  c : Wire

def cycle (a b c x : Wire) : Wire :=
  if x = a then b else if x = b then c else if x = c then a else x

def Call.act (p : Call) (g : Guards) (x : Wire) : Wire :=
  bif eqAt g p.edge then
    cycle p.a p.b p.c x
  else x

def run (g : Guards) (word : List Call) (x : Wire) : Wire :=
  word.foldr (fun p y => p.act g y) x

/-- A = (0 1 2), B = (0 1 3), C = (1 3 2).
Single test uses AB. Double test uses A C A⁻¹ C⁻¹.
Each individual call uses the specified edge as its own control. -/
def compile : Test → List Call
  | .single e => [⟨e,0,1,2⟩, ⟨e,0,1,3⟩]
  | .both e f => [⟨e,0,1,2⟩, ⟨f,1,3,2⟩, ⟨e,0,2,1⟩, ⟨f,1,2,3⟩]

theorem program_size :
    (tests.flatMap compile).length = 80 ∧ (tests.flatMap compile).length * 6 = 480 ∧
    (tests.flatMap compile).all (fun p =>
      p.a != p.b && p.b != p.c && p.a != p.c && p.edge.1 != p.edge.2) = true := by
  decide +kernel

theorem single (g : Guards) (e : Edge) :
    ∀ x, run g (compile (.single e)) x = bif eqAt g e then V x else x := by
  simp only [compile, run, List.foldr_cons, List.foldr_nil, Call.act]
  cases eqAt g e <;> decide +kernel

theorem conjunction (g : Guards) (e f : Edge) :
    ∀ x, run g (compile (.both e f)) x = bif eqAt g e && eqAt g f then V x else x := by
  simp only [compile, run, List.foldr_cons, List.foldr_nil, Call.act]
  cases eqAt g e <;> cases eqAt g f <;> decide +kernel

theorem one_test (g : Guards) (t : Test) (x : Wire) :
    run g (compile t) x = bif fires g t then V x else x := by
  cases t with
  | single e => exact single g e x
  | both e f => exact conjunction g e f x

theorem parity_action (g : Guards) (ts : List Test) (x : Wire) :
    run g (ts.flatMap compile) x = if ts.countP (fires g) % 2 = 1 then V x else x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.countP_cons]
    have append (u v : List Call) : run g (u ++ v) x = run g u (run g v x) := by
      simp only [run, List.foldr_append]
    rw [append, ih, one_test]
    cases fires g t with
    | false => simp
    | true =>
      rcases Nat.mod_two_eq_zero_or_one (ts.countP (fires g)) with h | h
      · have h' : (ts.countP (fires g) + 1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : (ts.countP (fires g) + 1) % 2 = 0 := by omega
        simp [h, h', involution]

/-- On every input word the same target permutation occurs. -/
theorem unconditional (g : Guards) (x : Wire) : run g (tests.flatMap compile) x = V x := by
  rw [parity_action, odd, ite_eq_left rfl]

/-- A target word may have arbitrary entries, including repeated names. -/
theorem on_words {α : Type} (g : Guards) (w : Wire → α) :
    (fun i => w (run g (tests.flatMap compile) i)) = (fun i => w (V i)) := by
  funext i
  rw [unconditional]

#print axioms enumeration
#print axioms odd_table
#print axioms odd
#print axioms involution
#print axioms program_size
#print axioms single
#print axioms conjunction
#print axioms one_test
#print axioms parity_action
#print axioms unconditional
#print axioms on_words

end Unprepared
