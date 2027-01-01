module

public import Distinctions.Observer.RallyGas

@[expose] public section

/-!
# Score a completed interval once

Filtering the opening and the reunion by disjoint classes removes double
counting along either participant. Reversing the complete mark experiment
defines a separate diagnostic. Equal value assigned to each event and
its reversed image cancels on the uniform input ensemble.
-/

namespace Distinctions.Observer.RallyGas.Jobs
open Mark

def starts (p : Pair) : Bool := decide (p = (a,a) ∨ p = (b,b))
def finishes (p : Pair) : Bool := decide (p = (a,b) ∨ p = (b,a) ∨ p = (t,t))
def turn (p : Pair) := reflection p.1 p.2

theorem split_classes : ∀ x y, starts (x,y) = true →
    turn (x,y) = false ∧ finishes (x,y) = false := by decide

/-- Along a single participant's consecutive contacts, an interval uses
a launch pass, a reflection and a finish pass. Matching the actual partner
is an additional test, so the disjointness applies to that subset too. -/
def interval (path : Nat → Pair) (n : Nat) : Prop :=
  starts (path n) = true ∧ turn (path (n+1)) = true ∧ finishes (path (n+2)) = true

theorem disjoint {path : Nat → Pair} {m n} (h : interval path m) (k : interval path n)
    (lt : m < n) : m+2 < n := by
  obtain ⟨ht,hf⟩ := split_classes (path n).1 (path n).2 k.1
  have h1 : n ≠ m+1 := by intro e; subst n; exact Bool.false_ne_true (ht.symm.trans h.2.1)
  have h2 : n ≠ m+2 := by intro e; subst n; exact Bool.false_ne_true (hf.symm.trans h.2.2)
  omega

abbrev Trial := Pair × Pair

def trials (score : Trial → Bool) :=
  sum3 fun i => sum3 fun j => sum3 fun x => sum3 fun y =>
    bit (score ((i,j),(x,y)))

def completed (p q : Pair) : Bool :=
  let v := inward best p q.1 q.2
  reflection p.1 q.1 && reflection q.2 p.2 && !(turn v) && finishes v

def job (D : Gate) (e : Trial) := starts e.1 && completed (D e.1) e.2

def separate :=
  let cell := fun (i j : Mark) =>
    sum3 fun x => sum3 fun y => bit (completed ((best (i,i)).1,(best (j,j)).2) (x,y))
  cell a a + cell a b + cell b a + cell b b

/-- Uniform quadruples give 18 starts in 81 trials. Splitting the two
outgoing histories uses four equally weighted opening combinations and
nine exterior pairs per combination. -/
theorem gross :
    trials (fun e => starts e.1) = 18 ∧ trials (job best) = 3 ∧
    trials (job id) = 2 ∧ separate = 3 := by decide

/-- The marks at the end of all four gates, now viewed as new inputs.
The two exterior marks are retained as well as the two center marks. -/
def reverseTrial (e : Trial) : Trial :=
  let p := best e.1
  let x := e.2.1
  let y := e.2.2
  (best (inward best p x y), ( (best (p.1,x)).1, (best (y,p.2)).2 ))

theorem reverse_twice (e : Trial) : reverseTrial (reverseTrial e) = e := by
  rcases e with ⟨⟨i,j⟩,x,y⟩
  exact (show ∀ i j x y, reverseTrial (reverseTrial ((i,j),(x,y))) = ((i,j),(x,y))
    from by decide) i j x y

theorem reverse_count :
    trials (fun e => job best (reverseTrial e)) = 3 ∧
    trials (fun e => job best e && job best (reverseTrial e)) = 0 ∧
    trials (fun e => starts e.1 && !(job best e)) = 15 := by decide

/-- A specified accounting convention. Equal-valued reverse trials exhaust
all gross credits before any nonnegative start or outstanding-job charges.
This compares marks alone, without a model of physical work or recovery. -/
theorem equal_value (value startCost missCost : Nat) :
    trials (job best) * value ≤
      trials (fun e => job best (reverseTrial e)) * value +
      trials (fun e => starts e.1) * startCost +
      trials (fun e => starts e.1 && !(job best e)) * missCost := by
  rw [gross.2.1, reverse_count.1, gross.1, reverse_count.2.2]
  omega

end Distinctions.Observer.RallyGas.Jobs
