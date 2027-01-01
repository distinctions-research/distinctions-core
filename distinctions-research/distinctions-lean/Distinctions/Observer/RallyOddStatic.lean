module

public import Distinctions.Observer.RallyOddSharp

@[expose] public section

/-!
# The same lower bound without a controller

The clocked construction can be made autonomous at any fixed deadline.
Each site now holds T+1 copies of a cell. In parallel, move copy i to
i+1 cyclically, applying the gate for its destination. One fixed local
map performs all these operations at every date. Its inverse works on
arbitrary cells, including inconsistent or unused copies.

At date t ≤ T the copy in position t carries exactly the state obtained
from copy zero at launch. Reading just that copy recovers the experiment
used for the lower bound. The alphabet uses (T+1)(1+3r) bits per site.
-/

namespace Distinctions.Observer.RallyTwin.Odd.Static

variable {r w T n : Nat}

abbrev Stack (r T : Nat) := Fin (T+1) → Cell r

def next (j : Fin (T+1)) : Fin (T+1) :=
  if h : j.val < T then ⟨j.val+1,by omega⟩ else ⟨0,by omega⟩

def prev (j : Fin (T+1)) : Fin (T+1) :=
  if j.val = 0 then ⟨T,by omega⟩ else ⟨j.val-1,by omega⟩

theorem prev_next (j : Fin (T+1)) : prev (next j) = j := by
  apply Fin.ext
  by_cases h : j.val < T
  · simp [next, h, prev]
  · simp [next, h, prev]; omega

theorem next_prev (j : Fin (T+1)) : next (prev j) = j := by
  apply Fin.ext
  by_cases h : j.val = 0
  · simp [prev, h, next]
  · simp [prev, h, next, show j.val-1 < T by omega]; omega

def experiment (r w T : Nat) : Protocol (Stack r T) Unit r w where
  choose _ _ := ()
  update _ near j :=
    gate false ((T-1)/2) j.val (fun d => near d (prev j))

def undo (r T : Nat) (_ : Unit) (near : Offset r → Stack r T) (i : Fin (T+1)) :=
  gate true ((T-1)/2) (next i).val (fun d => near d (next i))

/-- Neither the local update nor its inverse takes a date as an input. -/
def inverse (r w T : Nat) : LocalInverse (experiment r w T) r where
  back := undo r T
  undo _ f := by
    funext x i
    simp only [act, undo, experiment, prev_next]
    exact congrFun (cancel false ((T-1)/2) (next i).val (fun y => f y i)) x
  redo _ f := by
    funext x j
    simp only [act, undo, experiment, next_prev]
    exact congrFun (cancel true ((T-1)/2) j.val (fun y => f y j)) x

def first (f : Int → Stack r T) (x : Int) := f x ⟨0,by omega⟩

theorem active (w : Nat) (f : Int → Stack r T) (t : Nat) (h : t < T+1) (x : Int) :
    ((experiment r w T).run ((),f) t).2 x ⟨t,h⟩ =
      board w ((T-1)/2) (first f) t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Protocol.run, advance]
    change gate false ((T-1)/2) (t+1)
      (fun d => ((experiment r w T).run ((),f) t).2 (x + d.val)
        (prev (⟨t+1,h⟩ : Fin (T+1)))) = _
    apply congrArg (gate false ((T-1)/2) (t+1))
    funext d
    exact ih (by omega) (x + d.val)

/-- A static diary determines the clocked diary of copy zero, irrespective
of the launch values in the other copies. -/
theorem recover (f g : Int → Stack r T)
    (h : (experiment r w T).diary ((),f) T = (experiment r w T).diary ((),g) T) :
    (Odd.experiment r w ((T-1)/2)).diary (0,first f) T =
    (Odd.experiment r w ((T-1)/2)).diary (0,first g) T := by
  funext t
  apply Prod.ext
  · exact (clock w ((T-1)/2) (first f) t.val).trans (clock w _ (first g) t.val).symm
  funext i
  change board w ((T-1)/2) (first f) t.val i.val =
    board w ((T-1)/2) (first g) t.val i.val
  rw [← active w f t.val t.isLt, ← active w g t.val t.isLt]
  exact congrArg (fun e => e.2 i t) (congrFun h t)

def seed (r T : Nat) (x : Int) : Stack r T := fun _ => launch r ((T-1)/2) x

/-- A single reversible, time-independent rule at each radius and deadline
excludes every smaller ring for all positive window widths. -/
theorem sharp (hw : 0 < w) (r T : Nat) (pos : 0 < n) (m : Nat)
    (q : Unit) (z : Fin n → Stack r T)
    (h : (experiment r w T).diary ((),seed r T) T =
      (experiment r w T).ringDiary pos m (q,z) T) :
    w + 2*(((T+1)/2)*r) ≤ n := by
  cases q
  rw [unroll] at h
  apply lower hw r T pos m 0 (fun i => z i ⟨0,by omega⟩)
  rw [unroll]
  exact recover _ _ h

end Distinctions.Observer.RallyTwin.Odd.Static
