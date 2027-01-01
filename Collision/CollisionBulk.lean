module

public import CollisionArms

@[expose] public section

/-!
# Writing a long interval at bounded charge

The head runs east through unmarked cells. The mixer is present but
never active. The only conservation hypothesis is constancy on actual
deterministic steps. This includes diagonal expectations of a conserved
observable, even if the observable has off-diagonal entries.

The equality of transported values is polymorphic. Cost differences
and inequalities below use integer units. The local assumption in the
plateau theorem concerns only the price of adding the moving bit.
-/
namespace Collision.Bulk
open Wave Arms

def marks (n : Nat) : State
  | (i,.mark) => decide (0 ≤ i ∧ i < (n : Int))
  | _ => false

def insertEast (x : State) (k : Int) : State
  | (i,.east) => if i = k then true else x (i,.east)
  | c => x c

def write (n : Nat) : State := insertEast (marks n) n

theorem writes (n : Nat) : step (write n) = write (n+1) := by
  funext ⟨i,g⟩
  cases g <;> simp [step,write,insertEast,marks] <;> try omega
  by_cases h : i = n
  · subst i
    simp
    omega
  · rw [decide_eq_false h]
    rw [Bool.xor_false, Bool.eq_iff_iff]
    simp
    omega

theorem bypass (n : Nat) (i : Int) : ¬ ready (write n) i := by
  simp [ready,write,insertEast,marks,blank,-Bool.decide_and]
  omega

def invariant {α : Type} (E : State → α) : Prop :=
  ∀ x, (∀ i, ¬ ready (step x) i) → E (step x) = E x

theorem transported {α : Type} (E : State → α) (h : invariant E) (n : Nat) :
    E (write n) = E (write 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← writes, h _ (by rw [writes]; exact bypass _), ih]

def fee (E : State → Int) (x : State) (i : Int) := E (insertEast x i) - E x

theorem balance (E : State → Int) (h : invariant E) (n : Nat) :
    E (marks n) - E (marks 0) = fee E (marks 0) 0 - fee E (marks n) n := by
  have eq := transported E h n
  unfold write at eq
  simp at eq
  unfold fee
  omega

theorem bounded (E : State → Int) (h : invariant E) (C : Int)
    (bound : ∀ x i, -C ≤ fee E x i ∧ fee E x i ≤ C) (n : Nat) :
    -2*C ≤ E (marks n) - E (marks 0) ∧ E (marks n) - E (marks 0) ≤ 2*C := by
  rw [balance E h n]
  have := bound (marks 0) 0
  have := bound (marks n) n
  omega

/-- Translation invariant dependence of the increment on a neighborhood
of radius R. The total observable may include interactions. -/
def localFee (E : State → Int) (R : Nat) : Prop :=
  ∀ (x y : State) (i j : Int),
    (∀ k : Int, -(R : Int) ≤ k → k ≤ (R : Int) →
      ∀ g : Track, x (i+k,g) = y (j+k,g)) → fee E x i = fee E y j

theorem same_edge (m n R : Nat) (hm : R ≤ m) (hn : R ≤ n) (k : Int)
    (lo : -(R : Int) ≤ k) (_hi : k ≤ (R : Int)) (g : Track) :
    marks m (m+k,g) = marks n (n+k,g) := by
  cases g <;> rw [Bool.eq_iff_iff] <;> simp [marks] <;> omega

theorem plateau (E : State → Int) (h : invariant E) (R : Nat)
    (locality : localFee E R) (m n : Nat) (hm : R ≤ m) (hn : R ≤ n) :
    E (marks m) = E (marks n) := by
  have edge := locality (marks m) (marks n) m n (same_edge m n R hm hn)
  have left := balance E h m
  have right := balance E h n
  omega

end Collision.Bulk
