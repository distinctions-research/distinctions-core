module

public import Distinctions.Observer.Scheduled

@[expose] public section

/-!
# Two repairs with an isolated missed deadline

A calendar is a list of blocks. A false block lasts one job. A true
block lasts two jobs, with neither flag reported until after the
second answer. Each next block starts with all earlier flags available.
This describes arbitrary isolated common misses, including a miss on
the last edge. No report beyond the horizon affects the result.

Each strategy is a tree. Its next decision depends on the local received
words and the released flags. The error count is visible only in the
specification. Independent jobs include clean work and either reset.
-/

namespace Distinctions.Observer.Deadline
open Scheduled

/-- The answer depends only on the received pair at this local history. -/
structure Code where
  write : Bool → Word
  read : Word → Bool

structure Seen where
  word : Word
  flag : Bool
  deriving DecidableEq

structure Result where
  seen : Seen
  errors : ℕ

/-- Entering 10 from an even word is the compulsory toggle. -/
def useCode (c : Code) (b : Bool) (u : Job) : Result :=
  let w := c.write u.1
  let z := expose b w u.2
  ⟨⟨z, decide (w.1 = w.2 ∧ z = (true,false))⟩, if c.read z = u.1 then 0 else 1⟩

def Fallible (c : Code) (b : Bool) : Prop :=
  ∃ u, (useCode c b u).errors = 1

theorem no_common (c : Code) : ∃ b, Fallible c b := by
  obtain ⟨w,r⟩ := c
  have aux (f g : Fault) (b b' : Bool)
      (h : expose b (w false) f = expose b' (w true) g) :
      ∃ b, Fallible ⟨w,r⟩ b := by
    cases hr : r (expose b' (w true) g)
    · exact ⟨b',(true,g),by simp [useCode,hr]⟩
    · exact ⟨b,(false,f),by simp [useCode,h,hr]⟩
  exact aux .left .right (w true).1 (w false).2 rfl

private theorem matched_if {c : Code} {b : Bool} (h : ¬ Fallible c b) :
    matched c.write := by
  have different (f g : Fault) :
      expose b (c.write false) f ≠ expose b (c.write true) g := by
    intro he
    apply h
    cases hr : c.read (expose b (c.write true) g)
    · exact ⟨(true,g),by simp [useCode,hr]⟩
    · exact ⟨(false,f),by simp [useCode,he,hr]⟩
  unfold matched
  generalize c.write false = a at *
  generalize c.write true = d at *
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := d
  cases b <;> cases i <;> cases j <;> cases k <;> cases l <;>
    first | exact (different .left .left rfl).elim | exact (different .right .right rfl).elim |
      exact (different .left .right rfl).elim | exact (different .right .left rfl).elim | decide

/-- A perfect station can emit either flag by suitable local challenges. -/
theorem both_flags {c : Code} {b : Bool} (h : ¬ Fallible c b) (f : Bool) :
    ∃ u, (useCode c b u).seen.flag = f := by
  have hw : ∀ z : Bool, ∃ x, c.write x = (z,z) := by
    intro z
    rcases matched_if h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> cases z <;>
      first | exact ⟨false,hy⟩ | exact ⟨true,hx⟩
  cases f
  · obtain ⟨x,hx⟩ := hw false
    exact ⟨(x,.clean), by simp [useCode,expose,hx]⟩
  · cases b
    · obtain ⟨x,hx⟩ := hw true
      exact ⟨(x,.right), by simp [useCode,expose,hx]⟩
    · obtain ⟨x,hx⟩ := hw false
      exact ⟨(x,.left), by simp [useCode,expose,hx]⟩

structure Local where
  first : Code
  later : Seen → Code

structure Packet where
  start : Seen
  peer : Bool
  finish : Seen
  last : Bool

inductive Strategy : List Bool → Type where
  | stop : Strategy []
  | step {d : Bool} {ds : List Bool} (localRule : Local) (rest : Packet → Strategy ds) :
      Strategy (d :: ds)

abbrev PairJob := Job × Job

structure Block where
  packet : Packet
  errors : ℕ

def visit (d : Bool) (c : Local) (b : Bool) (u : PairJob) (r : Bool) : Result :=
  let i := useCode c.first b u.1
  if d then useCode (c.later i.seen) (b ^^ r) u.2 else i

/-- At the second deadline the first peer flag only enters through
the new law. The choice of code sees just the first local observation. -/
def block (d : Bool) (c : Local) (b : Bool) (u : PairJob) (r t : Bool) : Block :=
  let i := useCode c.first b u.1
  let j := visit d c b u r
  ⟨⟨i.seen,r,j.seen,if d then t else false⟩,i.errors + if d then j.errors else 0⟩

def moved (b : Bool) (p : Packet) : Bool := b ^^ p.peer ^^ p.last

def firstFlag (c : Local) (b : Bool) (u : PairJob) :=
  (useCode c.first b u.1).seen.flag

def side (d : Bool) (c e : Local) (a b : Bool) (u v : PairJob) : Block :=
  block d c a u (firstFlag e b v) (visit d e b v (firstFlag c a u)).seen.flag

/-- All independent choices of jobs must fit the two remaining caps. -/
def Safe : {ds : List Bool} → Strategy ds → Strategy ds → Bool → Bool → ℕ → ℕ → Prop
  | [], _, _, _, _, _, _ => True
  | d :: _, .step c f, .step e g, a, b, x, y => ∀ u v : PairJob,
    let l := side d c e a b u v
    let r := side d e c b a v u
    l.errors ≤ x ∧ r.errors ≤ y ∧
      Safe (f l.packet) (g r.packet) (moved a l.packet) (moved b r.packet)
        (x - l.errors) (y - r.errors)

def gaps : List Bool → ℕ
  | [] => 0
  | d :: ds => (if d then 1 else 0) + gaps ds

def potential (x y : ℕ) := x + y + min x y

def cap (ds : List Bool) := (2*gaps ds + 2)/3

end Distinctions.Observer.Deadline
