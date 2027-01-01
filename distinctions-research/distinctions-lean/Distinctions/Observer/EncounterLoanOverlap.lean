module

public import Distinctions.Observer.EncounterLoanWork
public import Distinctions.Observer.EncounterLoanLaws

@[expose] public section

/-!
# Two adjacent crossings borrowing from each other

Coordinates in a joint amplitude table are the A and B letter
pairs from the first crossing followed by A and B from the second.
The first stage uses both A pairs as work. Each one can borrow the
opposite B pair. The second stage reverses the roles, borrowing
work which has just been processed. No product state is assumed.
-/

noncomputable section
namespace Distinctions.Observer.EncounterLoan

abbrev Joint := Pair → Pair → Pair → Pair → ℂ

def firstA (m : Marks) (w : Joint) : Joint :=
  fun a b c d => stage m.1 m.2 (fun i j => w i b c j) a d

def secondA (m : Marks) (w : Joint) : Joint :=
  fun a b c d => stage m.1 m.2 (fun i j => w a j i d) c b

def firstB (m : Marks) (w : Joint) : Joint :=
  fun a b c d => stage m.1 m.2 (fun i j => w a i j d) b c

def secondB (m : Marks) (w : Joint) : Joint :=
  fun a b c d => stage m.1 m.2 (fun i j => w j b c i) d a

theorem disjoint_stages (m n : Marks) (w : Joint) :
    secondA n (firstA m w) = firstA m (secondA n w) ∧
    secondB n (firstB m w) = firstB m (secondB n w) := by
  constructor <;> funext a b c d <;> simp only [secondA,firstA,firstB,secondB,active]

def exchange (m n : Marks) (w : Joint) : Joint :=
  fun a b c d => secondB n (firstB m (secondA n (firstA m w))) a.swap b.swap c.swap d.swap

def desired (m : Marks) (p : Pair) := if (law false false).trade m.1 m.2 then p.swap else p

theorem acts (m : Marks) (p : Pair) : order m.1 m.2 p.swap = desired m p := by
  rcases m with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem reciprocal {L : Type*} (m n : Marks) (w : L → Joint) (l : L) (a b c d : Pair) :
    exchange m n (w l) a b c d =
      w l (desired m a) (desired m b) (desired n c) (desired n d) := by
  simp only [exchange,secondB,firstB,secondA,firstA,active,acts]

end Distinctions.Observer.EncounterLoan
