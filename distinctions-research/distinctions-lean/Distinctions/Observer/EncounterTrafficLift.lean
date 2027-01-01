module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Two families of jobs on a line

A slot is an incoming sleeve at a crossing. The last bit is false on
the positive sleeve and true on the negative sleeve. At a compulsory
turn the job changes sleeves. All dates, including the starting dates
of the nine-step periods, extend into the infinite past.

The rule bit selects color (false) or sum (true). The family bit is
true for drift (6,3) and false for drift (3,6). Its value need not
agree with the incoming sleeve bit at the origin.
-/

namespace Distinctions.Observer.EncounterTraffic

structure Slot where
  i : ℤ
  j : ℤ
  s : Bool
  deriving DecidableEq

abbrev Phase := Fin 9

def turn (rule : Bool) (x : Slot) : Bool :=
  if rule then decide (2 ≤ x.i % 3 + x.j % 3)
  else xor (decide (x.i % 3 = 0)) (decide (x.j % 3 = 0))

def step (rule : Bool) (x : Slot) : Slot :=
  if xor x.s (turn rule x) then ⟨x.i, x.j + 1, true⟩
  else ⟨x.i + 1, x.j, false⟩

def opposite (x : Slot) : Slot := ⟨x.i, x.j, !x.s⟩

def core (x : Slot) : ℤ := x.i - x.j + if x.s then 1 else 0

def move (a b : ℤ) (x : Slot) : Slot := ⟨x.i + 3*a, x.j + 3*b, x.s⟩

theorem compose (a b c d : ℤ) (x : Slot) :
    move a b (move c d x) = move (a+c) (b+d) x := by
  simp [move]
  omega

theorem rem (x a : ℤ) : (x + 3*a) % 3 = x % 3 := by omega

theorem turn_move (r : Bool) (a b : ℤ) (x : Slot) :
    turn r (move a b x) = turn r x := by simp [turn, move, rem]

theorem step_move (r : Bool) (a b : ℤ) (x : Slot) :
    step r (move a b x) = move a b (step r x) := by
  unfold step
  rw [turn_move]
  change (if xor x.s (turn r x) then _ else _) = _
  split <;> simp [move] <;> omega

def east (f : Bool) (n : ℤ) := if f then 2*n else n
def north (f : Bool) (n : ℤ) := if f then n else 2*n

/-- One period of the two trajectories starting at the origin. -/
def rep (rule family : Bool) (t : Phase) : Slot :=
  match rule, family with
  | false, false => ![⟨0,0,false⟩, ⟨1,0,false⟩, ⟨1,1,true⟩, ⟨1,2,true⟩,
       ⟨1,3,true⟩, ⟨2,3,false⟩, ⟨2,4,true⟩, ⟨2,5,true⟩, ⟨2,6,true⟩] t
  | false, true => ![⟨0,0,true⟩, ⟨0,1,true⟩, ⟨1,1,false⟩, ⟨2,1,false⟩,
       ⟨3,1,false⟩, ⟨3,2,true⟩, ⟨4,2,false⟩, ⟨5,2,false⟩, ⟨6,2,false⟩] t
  | true, true => ![⟨0,0,false⟩, ⟨1,0,false⟩, ⟨2,0,false⟩, ⟨2,1,true⟩,
       ⟨3,1,false⟩, ⟨4,1,false⟩, ⟨4,2,true⟩, ⟨5,2,false⟩, ⟨5,3,true⟩] t
  | true, false => ![⟨0,0,true⟩, ⟨0,1,true⟩, ⟨0,2,true⟩, ⟨1,2,false⟩,
       ⟨1,3,true⟩, ⟨1,4,true⟩, ⟨2,4,false⟩, ⟨2,5,true⟩, ⟨3,5,false⟩] t

def next (t : Phase) : Phase := ⟨(t.val+1)%9, by omega⟩

def carry (t : Phase) : ℤ := if t.val = 8 then 1 else 0

set_option maxHeartbeats 800000 in
theorem rep_step : ∀ r f t, step r (rep r f t) =
    move (east f (carry t)) (north f (carry t)) (rep r f (next t)) := by decide

/-- Period number n and phase t specify the incoming slot at date
3(a+b) + 9n + t on the translated path. -/
def path (r f : Bool) (a b n : ℤ) (t : Phase) : Slot :=
  move (a + east f n) (b + north f n) (rep r f t)

theorem advance (r f : Bool) (a b n : ℤ) (t : Phase) :
    step r (path r f a b n t) = path r f a b (n + carry t) (next t) := by
  unfold path
  rw [step_move, rep_step, compose]
  congr 1 <;> simp only [east, north] <;> split <;> omega

def residue (x : ℤ) : Fin 3 := ⟨(x%3).toNat, by omega⟩

def atlas (r : Bool) (x : Slot) : Bool × Phase :=
  let k : Fin 18 := ⟨6*(residue x.i).val + 2*(residue x.j).val + x.s.toNat, by
    cases h : x.s <;> simp <;> omega⟩
  match r with
  | false => ![(false,0), (true,0), (true,4), (true,1), (true,8), (true,5),
       (false,1), (false,4), (true,2), (false,2), (true,6), (false,3),
       (false,5), (false,8), (true,3), (false,6), (true,7), (false,7)] k
  | true => ![(true,0), (false,0), (true,4), (false,1), (false,8), (false,2),
       (true,1), (false,4), (true,5), (false,5), (false,3), (true,6),
       (true,2), (true,8), (false,6), (true,3), (true,7), (false,7)] k

theorem atlas_move (r : Bool) (a b : ℤ) (x : Slot) :
    atlas r (move a b x) = atlas r x := by
  simp [atlas, move, residue, rem]

set_option maxHeartbeats 800000 in
theorem atlas_rep : ∀ r f t, atlas r (rep r f t) = (f,t) := by decide

/-- Affine invariant of the translation modulo a full period. -/
def label (f : Bool) (a b : ℤ) := if f then a - 2*b else 2*a - b

def job (r : Bool) (x : Slot) : Bool × ℤ :=
  let ft := atlas r x
  let z := rep r ft.1 ft.2
  (ft.1, label ft.1 ((x.i - z.i)/3) ((x.j - z.j)/3))

theorem job_move (r : Bool) (a b : ℤ) (x : Slot) :
    job r (move a b x) = ((job r x).1, (job r x).2 + label (job r x).1 a b) := by
  unfold job
  rw [atlas_move]
  simp [move]
  unfold label
  split <;> omega

theorem job_path (r f : Bool) (a b n : ℤ) (t : Phase) :
    job r (path r f a b n t) = (f, label f a b) := by
  unfold path
  rw [job_move]
  simp only [job, atlas_rep, label, east, north]
  split <;> simp <;> omega

theorem period_kernel (f : Bool) (a b c d : ℤ) :
    label f a b = label f c d ↔ ∃ n, a = c + east f n ∧ b = d + north f n := by
  cases f <;> simp [label, east, north]
  · exact ⟨fun _ => ⟨a-c, by omega, by omega⟩, by rintro ⟨n, h, k⟩; omega⟩
  · exact ⟨fun _ => ⟨b-d, by omega, by omega⟩, by rintro ⟨n, h, k⟩; omega⟩

theorem residue_repr (x : ℤ) : (residue x).val + 3*(x/3) = x := by
  unfold residue
  simp only
  omega

set_option maxHeartbeats 1000000 in
theorem table_cover : ∀ r (i j : Fin 3) s,
    let x : Slot := ⟨i.val, j.val, s⟩
    let ft := atlas r x
    let y := rep r ft.1 ft.2
    move (-(y.i/3)) (-(y.j/3)) y = x := by decide

theorem cover (r : Bool) (x : Slot) :
    ∃ (f : Bool) (a b : ℤ) (t : Phase), path r f a b 0 t = x := by
  let z : Slot := ⟨(residue x.i).val, (residue x.j).val, x.s⟩
  let ft := atlas r z
  let y := rep r ft.1 ft.2
  have h : move (-(y.i/3)) (-(y.j/3)) y = z :=
    table_cover r (residue x.i) (residue x.j) x.s
  refine ⟨ft.1, x.i/3 + -(y.i/3), x.j/3 + -(y.j/3), ft.2, ?_⟩
  simp only [path, east, north, mul_zero, ite_self, add_zero]
  rw [← compose]
  change move _ _ (move _ _ y) = x
  rw [h]
  simp [move, z, residue_repr]

theorem job_step (r : Bool) (x : Slot) : job r (step r x) = job r x := by
  obtain ⟨f, a, b, t, rfl⟩ := cover r x
  rw [advance, job_path, job_path]

end Distinctions.Observer.EncounterTraffic
