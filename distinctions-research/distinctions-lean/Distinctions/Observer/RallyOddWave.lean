module

public import Distinctions.Observer.RallyOdd

@[expose] public section

/-!
# One autonomous wave rule for all deadlines

Each site holds two dates of a binary wave and a bit for each nonzero
offset of size at most r. The latter bits toggle when a neighbor's
current value is one. The current value becomes the old value on the
next step, so the inverse can undo every toggle within the same radius.

Two successive observations determine all the neighboring wave bits,
regardless of the initial toggles. This supplies the first layer on
each side. The wave equation then reconstructs another layer per pair
of dates. No clock, growing alphabet or deadline-specific launch is
needed.
-/

namespace Distinctions.Observer.RallyTwin.Odd.Wave

structure State (r : Nat) where
  old : Bool
  now : Bool
  tap : Bool → Fin r → Bool

variable {r w T n : Nat}

theorem State.same {a b : State r} (p : a.old = b.old) (q : a.now = b.now)
    (u : a.tap = b.tap) : a = b := by
  cases a
  cases b
  simp_all

def step (near : Offset r → State r) : State r where
  old := (near (zero r)).now
  now := (near (zero r)).old ^^ ((near (speed r false)).now ^^ (near (speed r true)).now)
  tap side d := (near (zero r)).tap side d ^^ (near (ray side d)).now

def back (near : Offset r → State r) : State r where
  old := (near (zero r)).now ^^ ((near (speed r false)).old ^^ (near (speed r true)).old)
  now := (near (zero r)).old
  tap side d := (near (zero r)).tap side d ^^ (near (ray side d)).old

def experiment (r w : Nat) : Protocol (State r) Unit r w where
  choose _ _ := ()
  update _ := step

theorem twice (a b : Bool) : (a ^^ b ^^ b) = a := by cases a <;> cases b <;> rfl

theorem xor_cancel {a b c : Bool} (h : (a ^^ b) = (a ^^ c)) : b = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

def inverse (r w : Nat) : LocalInverse (experiment r w) r where
  back _ := back
  undo _ f := by
    funext x
    apply State.same
    · simp only [experiment, act, back, step, zero, Int.add_zero, twice]
    · simp only [experiment, act, back, step, zero, Int.add_zero]
    · funext side d
      simp only [experiment, act, back, step, zero, Int.add_zero, twice]
  redo _ f := by
    funext x
    apply State.same
    · simp only [experiment, act, back, step, zero, Int.add_zero]
    · simp only [experiment, act, back, step, zero, Int.add_zero, twice]
    · funext side d
      simp only [experiment, act, back, step, zero, Int.add_zero, twice]

/-- Start a single left-moving pulse. Only these two time slices are
prepared, and no condition will be placed on the competing ring. -/
def pulse (r : Nat) (x : Int) : State r where
  old := decide (x = 0)
  now := decide (x + (r : Int) = 0)
  tap _ _ := false

def field (f : Int → State r) : Nat → Int → State r
  | 0 => f
  | t+1 => act step (field f t)

def value (f : Int → State r) (t : Nat) (x : Int) := (field f t x).now

theorem running (w : Nat) (f : Int → State r) (t : Nat) :
    ((experiment r w).run ((),f) t).2 = field f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Protocol.run, field]
    exact congrArg (act step) ih

theorem previous (f : Int → State r) (t : Nat) (x : Int) :
    (field f (t+1) x).old = value f t x := by
  simp only [field, step, act, zero, Int.add_zero, value]

theorem update (f : Int → State r) (t : Nat) (x : Int) :
    value f (t+1) x = ((field f t x).old ^^
      (value f t (x-r) ^^ value f t (x+r))) := by
  simp [value, field, act, step, speed, zero, Int.sub_eq_add_neg]

theorem equation (f : Int → State r) (t : Nat) (x : Int) :
    value f (t+2) x = (value f t x ^^
      (value f (t+1) (x-r) ^^ value f (t+1) (x+r))) := by
  rw [update, previous]

theorem moving (r t : Nat) (x : Int) :
    (field (pulse r) t x).old = decide (x + ↑(t*r) = 0) ∧
    value (pulse r) t x = decide (x + ↑((t+1)*r) = 0) := by
  induction t generalizing x with
  | zero =>
    simp only [field, value, pulse, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Int.natCast_zero, Int.add_zero,
      and_self]
  | succ t ih =>
    rw [previous, (ih x).2, update, (ih x).1, (ih (x-r)).2, (ih (x+r)).2]
    have a : x - r + ↑((t+1)*r) = x + ↑(t*r) := by
      rw [Nat.succ_mul, Int.natCast_add]; omega
    have b : x + r + ↑((t+1)*r) = x + ↑((t+1+1)*r) := by
      rw [Nat.succ_mul (t+1), Int.natCast_add]; omega
    rw [a, b]
    simp [← Bool.xor_assoc]

/-- Pointwise agreement throughout the observed diary. -/
def Seen (w T : Nat) (f g : Int → State r) : Prop :=
  ∀ t ≤ T, ∀ i : Fin w, field f t i.val = field g t i.val

variable {f g : Int → State r}

theorem toggle (f : Int → State r) (t : Nat) (x : Int) (side : Bool) (d : Fin r) :
    (field f (t+1) x).tap side d =
      ((field f t x).tap side d ^^ value f t (x + (ray side d).val)) := by
  simp only [field, act, step, zero, Int.add_zero, value]

theorem Seen.neighbor (h : Seen w T f g) (t : Nat) (ht : t < T)
    (i : Fin w) (side : Bool) (d : Fin r) :
    value f t (i.val + (ray side d).val) = value g t (i.val + (ray side d).val) := by
  have a := congrArg (fun s : State r => s.tap side d) (h (t+1) ht i)
  change (field f (t+1) i.val).tap side d = (field g (t+1) i.val).tap side d at a
  rw [toggle, toggle, h t (by omega)] at a
  exact xor_cancel a

theorem Seen.band (h : Seen w T f g) (hw : 0 < w) (t : Nat) (ht : t < T)
    (x : Int) (lo : -(r : Int) ≤ x) (hi : x < (w : Int) + r) :
    value f t x = value g t x := by
  by_cases neg : x < 0
  · let d : Fin r := ⟨(-x-1).toNat, by omega⟩
    have a := h.neighbor t ht ⟨0,hw⟩ false d
    simp only [ray, Bool.false_eq_true, if_false, Int.natCast_zero, Int.zero_add] at a
    rwa [show -((d.val : Int)+1) = x by dsimp [d]; omega] at a
  by_cases far : (w : Int) ≤ x
  · let d : Fin r := ⟨(x-w).toNat, by omega⟩
    have a := h.neighbor t ht ⟨w-1,by omega⟩ true d
    simp only [ray, if_true] at a
    rwa [show (↑(w-1 : Nat) : Int) + (↑d.val+1) = x by dsimp [d]; omega] at a
  have a := h t (by omega) ⟨x.toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ x)] at a
  exact congrArg State.now a

end Distinctions.Observer.RallyTwin.Odd.Wave
