module

public import RestartDial

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Exact distance to a productive state under the revision offers

The quotient remembers two parity bits and whether the two labels
agree. The sign of a proposed increment does not affect this quotient.
-/
namespace RestartRoute
open RestartDial

inductive Kind where
  | even | same | opposite
  deriving DecidableEq, Repr
open Kind

structure View where
  p : Bool
  q : Bool
  eq : Bool
  deriving DecidableEq, Repr

def valid (z : Job) := z.a.x%2=z.a.y%2 ∧ z.b.x%2=z.b.y%2
def view (z : Job) : View := ⟨odd z.a,odd z.b,label z.a == label z.b⟩
def swap (z : Job) := Job.mk z.b z.a
def exchange (s : View) := View.mk s.q s.p s.eq

def update (z : Job) (k : Kind) (d : Int) : Job :=
  let a := z.a
  let b := z.b
  match k with
  | even => if a.x%2=0 then ⟨⟨a.x+2*d,a.y⟩,b⟩ else z
  | same => if (a.x-a.y)%4=(b.x-b.y)%4 then ⟨⟨a.x+d,a.y+d⟩,b⟩ else z
  | opposite => if (a.x+a.y)%4=(b.x+b.y)%4 then ⟨⟨a.x+d,a.y-d⟩,b⟩ else z

def revise (z : Job) (first : Bool) (k : Kind) (d : Int) :=
  if first then update z k d else swap (update (swap z) k d)

def move (s : View) (k : Kind) : View :=
  match k with
  | even => if s.p then s else ⟨s.p,s.q,!s.eq⟩
  | same => if s.eq then ⟨!s.p,s.q,s.eq⟩ else s
  | opposite => if (s.p == s.q) == s.eq then ⟨!s.p,s.q,!s.eq⟩ else s

def step (s : View) (first : Bool) (k : Kind) :=
  if first then move s k else exchange (move (exchange s) k)

theorem inverse_update (z : Job) (k : Kind) (d : Int) :
    update (update z k d) k (-d) = z := by
  rcases z with ⟨⟨x,y⟩,b⟩
  cases k <;> simp only [update] <;> split <;> (try dsimp) <;>
    split <;> simp <;> omega

theorem inverse (z : Job) (f : Bool) (k : Kind) (d : Int) :
    revise (revise z f k d) f k (-d) = z := by
  have ss (x : Job) : swap (swap x) = x := rfl
  cases f <;> simp [revise,ss,inverse_update]

theorem closed (z : Job) (k : Kind) (d : Int) (h : valid z) :
    valid (update z k d) := by
  unfold valid at *
  cases k <;> simp only [update] <;> split <;> (try dsimp) <;> omega

theorem agree {s t : View} (p : s.p=true ↔ t.p=true) (q : s.q=true ↔ t.q=true)
    (e : s.eq=true ↔ t.eq=true) : s=t := by
  cases s
  cases t
  rw [View.mk.injEq]
  exact ⟨Bool.eq_iff_iff.mpr p,Bool.eq_iff_iff.mpr q,Bool.eq_iff_iff.mpr e⟩

theorem quotient (z : Job) (k : Kind) (d : Int) (h : valid z)
    (u : d=1 ∨ d= -1) :
    view (update z k d) = move (view z) k := by
  have bb (a b c : Bool) : ((a == b) = c) ↔ ((a=true ↔ b=true) ↔ c=true) := by decide +revert
  unfold valid at h
  rcases u with rfl|rfl <;> cases k <;> simp only [update,view,move,odd,label] <;>
    split <;> (try dsimp) <;> split <;>
    apply agree <;> simp [bb] at * <;> omega

theorem swapped (z : Job) : view (swap z) = exchange (view z) := by
  simp [view,swap,exchange,BEq.comm]

theorem lift (z : Job) (f : Bool) (k : Kind) (d : Int)
    (h : valid z) (u : d=1 ∨ d= -1) :
    valid (revise z f k d) ∧ view (revise z f k d) = step (view z) f k := by
  have s : valid (swap z) := And.symm h
  cases f
  · simp only [revise,step,Bool.false_eq_true,ite_false]
    exact ⟨And.symm (closed _ _ _ s),by rw [swapped,quotient _ _ _ s u,swapped]⟩
  · exact ⟨closed _ _ _ h,quotient _ _ _ h u⟩

theorem refuses (z : Job) (k : Kind) (d : Int) (h : valid z) (p : due z) :
    update z k d = z := by
  unfold valid at h
  simp [due,live,odd,label] at p
  cases k <;> simp only [update] <;> split <;> first | rfl | exfalso; omega

theorem fixed (z : Job) (f : Bool) (k : Kind) (d : Int) (h : valid z) (p : due z) :
    revise z f k d = z := by
  cases f
  · have q : due (swap z) := by simp [due,swap,live,Bool.and_comm,ne_comm] at *; exact p
    simp only [revise,Bool.false_eq_true,ite_false,refuses (swap z) k d (And.symm h) q]
    rfl
  · exact refuses _ _ _ h p

def distance (s : View) : Nat :=
  if s.p && s.q then 0 else if s.p || s.q then 1 else if s.eq then 2 else 3

def choice (s : View) := if distance s = 3 then even else if s.eq then same else opposite

theorem speed (s : View) (f : Bool) (k : Kind) :
    distance s ≤ distance (step s f k) + 1 := by
  rcases s with ⟨p,q,e⟩
  cases k <;> decide +revert

theorem progress (s : View) :
    distance s > 0 → distance (step s (!s.p) (choice s)) + 1 = distance s := by
  rcases s with ⟨p,q,e⟩
  decide +revert

theorem worst : valid ⟨⟨0,0⟩,⟨2,0⟩⟩ ∧ distance (view ⟨⟨0,0⟩,⟨2,0⟩⟩) = 3 := by
  constructor
  · exact ⟨rfl,rfl⟩
  · rfl

inductive Route : Job → Nat → Prop where
  | done {z : Job} : live z → Route z 0
  | next {z : Job} {f : Bool} {k : Kind} {d : Int} {n : Nat} :
      (d=1 ∨ d= -1) → Route (revise z f k d) n → Route z (n+1)

theorem target (z : Job) : live z ↔ distance (view z) = 0 := by
  change ((view z).p && (view z).q) = true ↔ _
  generalize view z = s
  rcases s with ⟨p,q,e⟩
  decide +revert

theorem shortest (z : Job) (n : Nat) (r : Route z n) (h : valid z) : distance (view z) ≤ n := by
  induction r with
  | done l => exact Nat.le_of_eq ((target _).mp l)
  | @next z f k d n u _ ih =>
    obtain ⟨a,b⟩ := lift z f k d h u
    have c := ih a
    rw [b] at c
    exact Nat.le_trans (speed _ f k) (Nat.succ_le_succ c)

theorem attain (n : Nat) (z : Job) (h : valid z) (e : distance (view z) = n) : Route z n := by
  induction n generalizing z with
  | zero => exact .done ((target _).mpr e)
  | succ n ih =>
    obtain ⟨a,b⟩ := lift z (!(view z).p) (choice (view z)) 1 h (.inl rfl)
    apply Route.next (f := !(view z).p) (k := choice (view z)) (d := 1) (.inl rfl)
    apply ih _ a
    rw [b]
    exact Nat.succ.inj ((progress (view z) (by omega)).trans e)

end RestartRoute
