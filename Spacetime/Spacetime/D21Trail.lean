module

public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

/- Native finite algebra for D21.
A history is listed most recent event first. A Boolean is the traveler's label
for the proof only. Angles are reals. A linear response accumulator is the
first-order coefficient of the difference between the shared and private
settings. No theorem on the probability of histories is assumed here. -/
namespace Trail21

structure Contact where
  a : ℝ
  m : ℝ
  b : ℝ

def residual (x : Contact) := x.b - x.m * x.a
def step (e : ℝ) (x : Contact) : Contact :=
  let y := x.a + e * residual x
  ⟨y, x.m+1, residual x + (x.m+1)*y⟩
def rev (x : Contact) : Contact := ⟨x.a,-x.m,-x.b⟩
def shift (c : ℝ) (x : Contact) : Contact := ⟨x.a+c,x.m,x.b+c*x.m⟩
theorem keep (x : Contact) (e : ℝ) : residual (step e x) = residual x := by
  simp [step, residual]
theorem undo (x : Contact) (e : ℝ) : rev (step e (rev (step e x))) = x := by
  cases x
  simp [rev, step, residual]; constructor <;> ring
theorem affine (x : Contact) (e c : ℝ) :
    step e (shift c x) = shift c (step e x) := by
  simp [step, shift, residual]; constructor <;> ring
theorem diff (x : Contact) (e : ℝ) :
    (step e x).b - x.b = x.a + e*(x.m+1)*residual x := by
  simp [step,residual]; ring
theorem first (a b m v : ℝ) :
    residual (⟨a,(step 0 ⟨v,m,b⟩).m,(step 0 ⟨v,m,b⟩).b⟩) =
    residual ⟨a,m,b⟩ + (v-a) := by
  simp [step, residual]; ring
theorem one_event (m b A B i j : ℝ) :
    (b+i*A+j*B-(m+i+j)*A) - (b+i*A-(m+i)*A) = j*(B-A) := by ring

variable {V : Type} [DecidableEq V]
abbrev Event (V : Type) := Bool × V
def seen (v : V) (w : Bool) : List (Event V) → ℕ
 | [] => 0
 | (u,z)::s => seen v w s + if u=w ∧ z=v then 1 else 0

def pairs : List (Event V) → ℕ
 | [] => 0
 | (w,v)::s => pairs s + seen v (!w) s

-- At zero coupling these are the two field sums, retained for the derivative.
def kick (m b A B : ℝ) (i j : ℕ) :=
  (b+(i:ℝ)*A+(j:ℝ)*B-(m+i+j)*A) - (b+(i:ℝ)*A-(m+i)*A)

-- Extra angle of the first walker minus extra angle of the second.
def linearGap (m b : V → ℝ) (A B : ℝ) : List (Event V) → ℝ
 | [] => 0
 | (true,v)::s => linearGap m b A B s +
     kick (m v) (b v) A B (seen v true s) (seen v false s)
 | (false,v)::s => linearGap m b A B s -
     kick (m v) (b v) B A (seen v false s) (seen v true s)

theorem accumulated (m b : V → ℝ) (A B : ℝ) (s : List (Event V)) :
    linearGap m b A B s = (pairs s : ℝ) * (B-A) := by
  induction s with
  | nil => simp [linearGap,pairs]
  | cons e s ih =>
    rcases e with ⟨w,v⟩
    cases w <;> simp [linearGap, pairs, ih, kick] <;> ring

#print axioms keep
#print axioms undo
#print axioms affine
#print axioms diff
#print axioms first
#print axioms one_event
#print axioms accumulated
end Trail21
