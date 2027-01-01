module

public import Std

@[expose] public section

/-!
# Two dial calls and revival

Use integer lifts of the two differences. Only residues enter the sign.
A trit shift is relative to the chosen actor. A turn of one difference
is a call, not an intervening revision.
-/
namespace RestartDial

structure V where
  x : Int
  y : Int
  deriving DecidableEq

def J (a : V) : V := ⟨-a.y,a.x⟩
def dot (a b : V) := a.x*b.x+a.y*b.y
def tau (x : Int) : Int :=
  if x%8=0 ∨ x%8=4 then 0 else if x%8<4 then 1 else -1

theorem odd_sign (x : Int) : tau (-x) = -tau x := by
  unfold tau
  split <;> split <;> first | omega | split <;> omega

theorem turn_left (a b : V) :
    dot (J (J a)) b = -dot a b := by
  simp [dot,J,Int.neg_mul]; omega

theorem turn_right (a b : V) :
    dot a (J b) = -dot (J a) b ∧ dot (J a) (J b) = dot a b := by
  simp only [dot,J,Int.neg_mul,Int.mul_neg,Int.neg_neg]; omega

structure Job where
  a : V
  b : V
  deriving DecidableEq

def call (z : Job) (s : Bool) :=
  if s then Job.mk (J z.a) z.b else Job.mk z.a (J z.b)

def g (z : Job) := dot z.a z.b
def h (z : Job) := dot (J z.a) z.b
def first (z : Job) := tau (h z-g z)
def other (z : Job) := tau (h z+g z)
def shift (z : Job) (s : Bool) :=
  if s then tau (g (call z s)-g z) else -tau (g (call z s)-g z)

def ready (z : Job) := first z = -other z ∧ first z ≠ 0
def pending (z : Job) := first z = other z ∧ first z ≠ 0

theorem pair_scores (z : Job) (s : Bool) :
    g (call z s) = (if s then h z else -h z) ∧
    h (call z s) = (if s then -g z else g z) := by
  cases s <;> simp [call,g,h,turn_left,(turn_right _ _).1,(turn_right _ _).2]

theorem actual_shift (z : Job) (s : Bool) :
    shift z s = if s then first z else other z := by
  unfold shift first other
  rw [(pair_scores z s).1]
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    rw [show -h z-g z = -(h z+g z) by omega,odd_sign,Int.neg_neg]
  · rfl

theorem score_pair (z : Job) (s : Bool) :
    first (call z s) = (if s then -other z else other z) ∧
    other (call z s) = (if s then first z else -first z) := by
  unfold first other
  rw [(pair_scores z s).1,(pair_scores z s).2]
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    rw [show g z- -h z=h z+g z by omega,show g z+ -h z = -(h z-g z) by omega,odd_sign]
    exact ⟨rfl,rfl⟩
  · simp only [ite_true]
    rw [show -g z-h z= -(h z+g z) by omega,show -g z+h z=h z-g z by omega,odd_sign]
    exact ⟨rfl,rfl⟩

theorem start (z : Job) (r : ready z) (s : Bool) :
    pending (call z s) ∧ shift z s = first (call z s) := by
  unfold ready at r
  unfold pending
  rw [actual_shift,(score_pair z s).1,(score_pair z s).2]
  obtain ⟨a,b⟩ := r
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,and_true] <;> omega

theorem finish (z : Job) (r : pending z) (s : Bool) :
    ready (call z s) ∧ shift z s = first z := by
  unfold pending at r
  unfold ready
  rw [actual_shift,(score_pair z s).1,(score_pair z s).2]
  obtain ⟨a,b⟩ := r
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,and_true] <;> omega

theorem both_choices (z : Job) (r : ready z) (s t : Bool) :
    shift z s = shift (call z s) t ∧ ready (call (call z s) t) := by
  obtain ⟨q,p⟩ := start z r s
  obtain ⟨a,b⟩ := finish _ q t
  exact ⟨p.trans b.symm, a⟩

/-- A valid difference has equal parities. The first coordinate and
the quotient of the second by two give 32 representatives. -/
def decode (i : Nat) : V := ⟨i%8,2*(i/8)+i%2⟩

def paired (i j : Nat) : Job := ⟨decode i,decode j⟩
def odd (a : V) : Bool := a.x%2 == 1
def label (a : V) := (a.x-a.y)%4

def live (z : Job) := odd z.a && odd z.b
def due (z : Job) := live z && (label z.a != label z.b)

def check (i j : Nat) : Bool :=
  let z := paired i j
  (live z == ((first z != 0) && (other z != 0))) &&
  ((!live z) == ((first z == 0) && (other z == 0))) &&
  (due z == ((first z == other z) && (first z != 0))) &&
  ((live z && !due z) == ((first z == -other z) && (first z != 0)))

set_option maxHeartbeats 1000000
theorem labels : ∀ i j : Fin 32, check i j = true := by decide +kernel

def census (test : Job → Bool) : Nat :=
  ((List.range 32).map fun i => (List.range 32).countP fun j => test (paired i j)).sum

theorem counts : census due = 128 ∧ census live = 256 ∧
    census (fun z => !live z) = 768 := by decide +kernel

end RestartDial
