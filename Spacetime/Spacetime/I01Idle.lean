module

public import Std

@[expose] public section

/-!
A passive record, a shared cut and exact decoding times.
Classical reversible model. One round has source, destination, source contacts,
then the same fixed register rotation at each endpoint.
-/

namespace Idle

abbrev Word := Bool × Bool
def zero : Word := (false, false)
def rot (x : Word) : Word := (x.2, x.1)

structure Bus where
  a : Bool
  b : Bool
  z : Bool
deriving Repr, DecidableEq

/-- Vacant and occupied preparations. A vacant orientation may be unknown. -/
def vac (b : Bool) : Bus := ⟨b,!b,false⟩
def occ (b : Bool) : Bus := ⟨b,b,false⟩
def count (c : Bus) : Nat := c.a.toNat + c.b.toNat

/-- Exchange the bit z and, if present, the orientation of a mixed pair. -/
def touch (c : Bus) (w : Word) : Bus × Word :=
  if c.a = c.b then (⟨c.a,c.b,w.1⟩, (c.z,w.2))
  else (⟨w.2,!w.2,w.1⟩, (c.z,c.a))

theorem touch_inv (c : Bus) (x : Word) :
    touch (touch c x).1 (touch c x).2 = (c,x) := by
  rcases c with ⟨a,b,z⟩
  rcases x with ⟨u,v⟩
  cases a <;> cases b <;> cases z <;> cases u <;> cases v <;> decide

theorem conserved (c : Bus) (x : Word) : count (touch c x).1 = count c := by
  rcases c with ⟨a,b,z⟩
  rcases x with ⟨u,v⟩
  cases a <;> cases b <;> cases z <;> cases u <;> cases v <;> decide

/-- The entire crossing state at the cut has one free bit in either occupied sector.
No reference to the chosen gate is needed. -/
theorem one_free (c : Bus) (b : Bool) (h : count c = count (occ b)) :
    c = ⟨b,b,c.z⟩ := by
  rcases c with ⟨u,v,z⟩
  cases u <;> cases v <;> cases b <;> simp_all [count,occ]

/-- A receiver given even the value of b cannot recover a uniform word from
one crossing on every input. All fixed receiver-side context can enter D. -/
theorem no_full_word (b : Bool) (E : Word → Bus) (D : Bus → Word)
    (h : ∀ x, count (E x) = count (occ b)) :
    ¬ (∀ x, D (E x) = x) := by
  intro dec
  let f : Bool → Word := fun u => D ⟨b,b,u⟩
  have im (x : Word) : f false = x ∨ f true = x := by
    have h1 := dec x
    rw [one_free (E x) b (h x)] at h1
    cases hz : (E x).z <;> rw [hz] at h1
    · exact Or.inl h1
    · exact Or.inr h1
  rcases im (false,false) with h0|h0 <;>
    rcases im (false,true) with h1|h1 <;>
    rcases im (true,false) with h2|h2 <;> simp_all

structure State where
  s : Word
  c : Bus
  d : Word
deriving Repr, DecidableEq

def left (x : State) : State :=
  let (c,s) := touch x.c x.s
  ⟨s,c,x.d⟩

def right (x : State) : State :=
  let (c,d) := touch x.c x.d
  ⟨x.s,c,d⟩

def turn (x : State) : State := ⟨rot x.s,x.c,rot x.d⟩
def step (x : State) : State := turn (left (right (left x)))
def undo (x : State) : State := left (right (left (turn x)))

theorem left_inv (x : State) : left (left x) = x := by
  rcases x with ⟨s,c,d⟩
  simp [left,touch_inv]

theorem right_inv (x : State) : right (right x) = x := by
  rcases x with ⟨s,c,d⟩
  simp [right,touch_inv]

theorem turn_inv (x : State) : turn (turn x) = x := rfl

theorem reversible (x : State) : undo (step x) = x ∧ step (undo x) = x := by
  simp [undo,step,left_inv,right_inv,turn_inv]

theorem step_conserved (x : State) : count (step x).c = count x.c := by
  simp [step, turn, right, left, conserved]

def run : Nat → State → State
  | 0,x => x
  | n+1,x => step (run n x)

theorem passive (b : Bool) (n : Nat) : run n ⟨zero,occ b,zero⟩ = ⟨zero,occ b,zero⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih]
    cases b <;> decide

theorem record (b : Bool) (s d : Word) (n : Nat) :
    let c := (run n ⟨s,occ b,d⟩).c
    c.a = b ∧ c.b = b := by
  have hc : count (run n ⟨s,occ b,d⟩).c = count (occ b) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run, step_conserved, ih]
  have hh := one_free _ b hc
  exact ⟨congrArg Bus.a hh,congrArg Bus.b hh⟩

/-- Conjugating a transposition by a crossing with a temporary register restores
the register on every input, even when both endpoint words are unknown. -/
theorem mixed_round (s d : Word) (b z : Bool) :
    step ⟨s,⟨b,!b,z⟩,d⟩ = ⟨rot d,⟨b,!b,z⟩,rot s⟩ := by
  rcases s with ⟨u,v⟩
  rcases d with ⟨p,q⟩
  cases b <;> cases z <;> cases u <;> cases v <;> cases p <;> cases q <;> decide

theorem same_round (s d : Word) (b z : Bool) :
    step ⟨s,⟨b,b,z⟩,d⟩ = ⟨(s.2,d.1),⟨b,b,z⟩,(d.2,s.1)⟩ := by
  rcases s with ⟨u,v⟩
  rcases d with ⟨p,q⟩
  cases b <;> cases z <;> cases u <;> cases v <;> cases p <;> cases q <;> decide

theorem all_buses_return (x : State) : (step x).c = x.c := by
  rcases x with ⟨s,⟨b,b',z⟩,d⟩
  cases b <;> cases b'
  · have he := congrArg State.c (same_round s d false z)
    exact he
  · have he := congrArg State.c (mixed_round s d false z)
    exact he
  · have he := congrArg State.c (mixed_round s d true z)
    exact he
  · have he := congrArg State.c (same_round s d true z)
    exact he

theorem vacant_passive (b : Bool) (n : Nat) : run n ⟨zero,vac b,zero⟩ = ⟨zero,vac b,zero⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih]
    cases b <;> decide

theorem occupied_second (s d : Word) (b z : Bool) :
    run 2 ⟨s,⟨b,b,z⟩,d⟩ = ⟨d,⟨b,b,z⟩,s⟩ := by
  simp [run,same_round]

theorem first_bit_same (s d : Word) (b : Bool) :
    (step ⟨s,vac b,d⟩).d.2 = s.1 ∧ (step ⟨s,occ b,d⟩).d.2 = s.1 := by
  simp [vac,occ,mixed_round,same_round,rot]

/-- Exact fixed point in the record sector, even within each round. -/
theorem no_idle_contact_work (b : Bool) :
    touch (occ b) zero = (occ b, zero) := by
  cases b <;> decide

/-- The complementary control can also carry a bit at round boundaries.
At the first contact this bit is held by the source instead. -/
theorem borrowed (s : Word) (b : Bool) :
    (touch (vac b) s).2.2 = b ∧ (touch (vac b) s).1.a = s.2 := by
  rcases s with ⟨u,v⟩
  cases b <;> cases u <;> cases v <;> decide

/-- A physical end-to-end probe reads the sector type after one round. -/
theorem read_sector (c : Bus) :
    (step ⟨(false,true),c,zero⟩).d.1 = (c.a != c.b) := by
  rcases c with ⟨a,b,z⟩
  cases a <;> cases b <;> cases z <;> decide

/-- A local observation of the stored letter is an extra observable.
The two endpoints alone cannot read its sign by a full round. -/
theorem hidden_sign (w d : Word) (z : Bool) :
    let x := step ⟨w,⟨false,false,z⟩,d⟩
    let y := step ⟨w,⟨true,true,z⟩,d⟩
    x.s = y.s ∧ x.d = y.d := by
  simp [same_round]

/-- The type probe restores the entire bus after its round. -/
theorem probe_preserves (c : Bus) :
    (step ⟨(false,true),c,zero⟩).c = c := all_buses_return _

#print axioms touch_inv
#print axioms conserved
#print axioms one_free
#print axioms read_sector
#print axioms hidden_sign
#print axioms probe_preserves
#print axioms no_full_word
#print axioms reversible
#print axioms passive
#print axioms record
#print axioms mixed_round
#print axioms same_round
#print axioms all_buses_return
#print axioms vacant_passive
#print axioms no_idle_contact_work
#print axioms borrowed
#print axioms occupied_second
#print axioms first_bit_same

end Idle
