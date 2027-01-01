module

public import Distinctions.Observer.RallyInverse

@[expose] public section

/-!
# A reversible experiment looking in both directions

Fix a positive radius r and a deadline 2k+1. Each site carries 1+3r bits,
independent of k and the window width. The controller counts steps.

* A stationary source never changes.
* On step one the r shift tracks sample offsets 1 through r. Afterward all
  run at speed r, sweeping the entire one-sided interval in the diary.
* Two arms run away from the observed window for k steps. On the middle
  step the probes XOR in stationary bits at offsets 1 through r on their
  own side. They then retrace their paths for k steps.

Subtracting the first probe readings from the last cancels all the initial
probe values. The comparison works for an arbitrary launch on the ring.
Every update with the clock held fixed has a radius-r inverse.
-/

namespace Distinctions.Observer.RallyTwin.Odd

structure Cell (r : Nat) where
  source : Bool
  shift : Fin r → Bool
  probe : Bool → Fin r → Bool

variable {r w k n : Nat}

theorem Cell.same {c d : Cell r} (h : c.source = d.source)
    (i : c.shift = d.shift) (j : c.probe = d.probe) : c = d := by
  cases c
  cases d
  simp_all

def zero (r : Nat) : Offset r := ⟨0, by omega⟩

def ray (side : Bool) (d : Fin r) : Offset r :=
  ⟨if side then (d.val : Int) + 1 else -((d.val : Int) + 1), by split <;> omega⟩

def speed (r : Nat) (side : Bool) : Offset r :=
  ⟨if side then (r : Int) else -(r : Int), by split <;> omega⟩

def stride (t : Nat) (d : Fin r) : Offset r :=
  if t = 1 then ray true d else speed r true

def direction (r k t : Nat) (side : Bool) : Offset r :=
  if t ≤ k then speed r (!side) else speed r side

def orient (back : Bool) (d : Offset r) : Offset r :=
  if back then ⟨-d.val, by have := d.property; omega⟩ else d

theorem retreat (back : Bool) (x : Int) (d : Offset r) :
    x + (orient (!back) d).val + (orient back d).val = x := by
  cases back <;> simp [orient] <;> omega

def gate (back : Bool) (k t : Nat) (near : Offset r → Cell r) : Cell r where
  source := (near (zero r)).source
  shift d := (near (orient back (stride t d))).shift d
  probe side d :=
    if t = k+1 then
      (near (zero r)).probe side d ^^ (near (ray side d)).source
    else
      (near (orient back (direction r k t side))).probe side d

def experiment (r w k : Nat) : Protocol (Cell r) Nat r w where
  choose t _ := t+1
  update := gate false k

theorem cancel (back : Bool) (k t : Nat) (f : Int → Cell r) :
    act (gate (!back) k t) (act (gate back k t) f) = f := by
  funext x
  apply Cell.same
  · simp [act, gate, zero]
  · funext d
    simp only [act, gate, retreat]
  · funext side d
    by_cases h : t = k+1
    · simp [act, gate, zero, h, Bool.xor_assoc]
    · simp only [act, gate, if_neg h, retreat]

def inverse (r w k : Nat) : LocalInverse (experiment r w k) r where
  back := gate true k
  undo := cancel false k
  redo := cancel true k

/-- The observed array at date t, starting from clock zero. -/
def board (w k : Nat) (f : Int → Cell r) (t : Nat) :=
  ((experiment r w k).run (0,f) t).2

theorem clock (w k : Nat) (f : Int → Cell r) (t : Nat) :
    ((experiment r w k).run (0,f) t).1 = t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih

theorem advance (w k : Nat) (f : Int → Cell r) (t : Nat) :
    board w k f (t+1) = act (gate false k (t+1)) (board w k f t) := by
  unfold board
  rw [Protocol.run, Protocol.step]
  change act (gate false k (((experiment r w k).run (0,f) t).1 + 1)) _ = _
  rw [clock]

theorem stationary (w k : Nat) (f : Int → Cell r) (t : Nat) (x : Int) :
    (board w k f t x).source = (f x).source := by
  induction t with
  | zero => rfl
  | succ t ih => rw [advance]; simpa [act, gate, zero] using ih

/-- In r tracks, date t+1 covers all offsets from tr+1 through (t+1)r. -/
theorem sweep (w k : Nat) (f : Int → Cell r) (t : Nat) (x : Int) (d : Fin r) :
    (board w k f (t+1) x).shift d = (f (x + ↑(t*r) + d.val + 1)).shift d := by
  induction t generalizing x with
  | zero =>
    rw [advance]
    change (f (x + ((d.val : Int) + 1))).shift d = _
    rw [Nat.zero_mul, Int.natCast_zero, Int.add_zero, Int.add_assoc]
  | succ t ih =>
    rw [advance]
    simp only [act, gate, orient, Bool.false_eq_true, if_false, stride,
      if_neg (show t+1+1 ≠ 1 by omega), speed, if_true, ih]
    rw [Nat.succ_mul, Int.natCast_add]
    congr 2
    omega

theorem speed_flip (r : Nat) (side : Bool) :
    (speed r (!side)).val = -(speed r side).val := by
  cases side <;> simp [speed]

theorem outbound (w k : Nat) (f : Int → Cell r) (t : Nat) (ht : t ≤ k)
    (x : Int) (side : Bool) (d : Fin r) :
    (board w k f t x).probe side d =
      (f (x - (t : Int) * (speed r side).val)).probe side d := by
  induction t generalizing x with
  | zero =>
    rw [Int.natCast_zero, Int.zero_mul, Int.sub_zero]
    rfl
  | succ t ih =>
    rw [advance]
    simp only [act, gate, if_neg (show t+1 ≠ k+1 by omega), orient,
      Bool.false_eq_true, if_false, direction, if_pos ht, speed_flip,
      ih (by omega), Int.natCast_succ, Int.add_mul, Int.one_mul]
    refine congrArg (fun i => (f i).probe side d) ?_
    omega

theorem inbound (w k : Nat) (f : Int → Cell r) (t : Nat)
    (x : Int) (side : Bool) (d : Fin r) :
    (board w k f (k+1+t) x).probe side d =
      (board w k f (k+1) (x + (t : Int) * (speed r side).val)).probe side d := by
  induction t generalizing x with
  | zero => rw [Int.natCast_zero, Int.zero_mul, Int.add_zero]
  | succ t ih =>
    rw [← Nat.add_assoc, advance]
    simp only [act, gate, if_neg (show k+1+t+1 ≠ k+1 by omega), orient,
      Bool.false_eq_true, if_false, direction, if_neg (show ¬ k+1+t+1 ≤ k by omega),
      ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    refine congrArg (fun i => (board w k f (k+1) i).probe side d) ?_
    omega

def target (k : Nat) (x : Int) (side : Bool) (d : Fin r) :=
  x + (k : Int) * (speed r side).val + (ray side d).val

/-- Every probe comes home carrying exactly one additional bit. -/
theorem echo (w k : Nat) (f : Int → Cell r) (x : Int) (side : Bool) (d : Fin r) :
    (board w k f (2*k+1) x).probe side d =
      ((f x).probe side d ^^ (f (target k x side d)).source) := by
  rw [show 2*k+1 = k+1+k by omega, inbound, advance]
  simp only [act, gate, if_true, zero, Int.add_zero, stationary,
    outbound w k f k (Nat.le_refl k), Int.add_sub_cancel, target]

end Distinctions.Observer.RallyTwin.Odd
