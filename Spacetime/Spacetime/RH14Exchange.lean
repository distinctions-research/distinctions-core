module

public import Std

@[expose] public section

/-!
The two-rail exchange extension at the leaves.
All operators are given on arbitrary amplitude functions. Denominators
are cleared, so neither radicals nor matrix libraries are required.
-/
namespace ReturnHome.Exchange

open Lean.Grind
abbrev Ket (A K : Type) := A → A → A → K
variable {A K : Type} [CommRing K]

def plus (v : Ket A K) : Ket A K := fun a b c => v b a c + v a c b
def minus (v : Ket A K) : Ket A K := fun a b c => v b a c - v a c b
def cyclic (v : Ket A K) : Ket A K := fun a b c => v a b c + v b c a + v c a b
def mixed (v : Ket A K) : Ket A K := fun a b c => 2*v a b c - v b c a - v c a b

theorem plus_square (v : Ket A K) (a b c : A) :
    plus (plus v) a b c = v a b c + cyclic v a b c := by
  unfold plus cyclic
  grind

theorem minus_square (v : Ket A K) : minus (minus v) = mixed v := by
  funext a b c
  unfold minus mixed
  grind

theorem joint_square (v : Ket A K) (a b c : A) :
    plus (plus v) a b c + minus (minus v) a b c = 4*v a b c := by
  unfold plus minus
  grind

theorem resolution (v : Ket A K) (a b c : A) :
    cyclic v a b c + mixed v a b c = 3*v a b c := by
  unfold cyclic mixed
  grind

theorem projectors (v : Ket A K) (a b c : A) :
    cyclic (cyclic v) a b c = 3*cyclic v a b c ∧
    mixed (mixed v) a b c = 3*mixed v a b c ∧
    cyclic (mixed v) a b c = 0 ∧ mixed (cyclic v) a b c = 0 := by
  unfold cyclic mixed
  grind

theorem commutes (v : Ket A K) :
    plus (mixed v) = mixed (plus v) ∧ minus (mixed v) = mixed (minus v) := by
  constructor <;> funext a b c <;> unfold mixed <;> simp only [plus, minus] <;> grind

/-- On binary data any triple has a repeated label. The cyclic sum is
therefore invariant also under reflections. This implication can fail for
an alphabet containing three distinct values. -/
theorem qubit_reflections (v : Ket Bool K) (a b c : Bool) :
    cyclic v b a c = cyclic v a b c ∧ cyclic v a c b = cyclic v a b c := by
  cases a <;> cases b <;> cases c <;> unfold cyclic <;> grind

theorem qubit_dark (v : Ket Bool K) (a b c : Bool) :
    minus (cyclic v) a b c = 0 ∧ plus (cyclic v) a b c = 2*cyclic v a b c := by
  obtain ⟨h,k⟩ := qubit_reflections v a b c
  unfold plus minus
  rw [h,k]
  grind

/-- On the mixed component the unnormalized positive operator squares
to identity. k normalized positive outcomes thus have effect 4^(-k). -/
def times (f : Ket A K → Ket A K) : Nat → Ket A K → Ket A K
  | 0 => id
  | n+1 => fun v => f (times f n v)

theorem repeat_positive (v : Ket A K) (k : Nat) :
    times plus (k*2) (mixed v) = mixed v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul]
    change plus (plus (times plus (k*2) (mixed v))) = mixed v
    rw [ih]
    funext a b c
    rw [plus_square, (projectors v a b c).2.2.1]
    grind

#print axioms plus_square
#print axioms minus_square
#print axioms joint_square
#print axioms resolution
#print axioms projectors
#print axioms commutes
#print axioms qubit_reflections
#print axioms qubit_dark
#print axioms repeat_positive
end ReturnHome.Exchange
