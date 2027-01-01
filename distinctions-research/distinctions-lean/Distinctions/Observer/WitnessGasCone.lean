module

public import Distinctions.Observer.WitnessGasEcho

@[expose] public section

/-!
# Initial records from later transactions

The traffic supplies a comparison at each contact. Flight and scatter act
on actual left and right slots. The inverse works on malformed inputs too.
-/
namespace Distinctions.Observer.WitnessGas.Echo
namespace Line

abbrev Slot := K × K
abbrev Cell := Slot × Slot
abbrev Slice := Int → Cell
abbrev World := Nat → Int → K
abbrev History := Nat → Slice

def kick (v : Cell) : K := u (plus v.1.1 v.2.1)
def scatter (d : K) (v : Cell) : Cell :=
  ((s d (kick v) v.1.2,v.1.1), (s d (kick v) v.2.2,v.2.1))
def inverse (d : K) (v : Cell) : Cell :=
  let h := u (plus v.1.2 v.2.2)
  ((v.1.2,s d h v.1.1), (v.2.2,s d h v.2.1))

theorem local_back (d : K) (v : Cell) : inverse d (scatter d v) = v := by
  simp [scatter, inverse, kick, transposition]

theorem local_forth (d : K) (v : Cell) : scatter d (inverse d v) = v := by
  simp [scatter, inverse, kick, transposition]

def flight (v : Slice) : Slice := fun x => ((v (x-1)).2,(v (x+1)).1)
theorem fly_twice (v : Slice) (x : Int) : flight (flight v) x = v x := by
  simp [flight]

def advance (d : Int → K) (v : Slice) := flight (fun x => scatter (d x) (v x))
def retreat (d : Int → K) (v : Slice) := fun x => inverse (d x) (flight v x)

theorem back (d : Int → K) (v : Slice) : retreat d (advance d v) = v := by
  funext x
  simp only [retreat, advance, fly_twice, local_back]

theorem forth (d : Int → K) (v : Slice) : advance d (retreat d v) = v := by
  funext x
  simp only [advance, retreat, local_forth, fly_twice]

variable (d : World) (v : History)

def Runs : Prop := ∀ t, v (t+1) = advance (d t) (v t)
def issued (t : Nat) (x : Int) : K := (scatter (d t x) (v t x)).1.1
def Pass (t : Nat) (x : Int) : Prop :=
  (v t x).1.2 = (v t x).2.2 ∧ ((v t x).1.2 = d t x ∨ issued d v t x = d t x)
def records (p q r : K) : Cell := ((p,r),(q,r))

theorem both {t x} (h : Pass d v t x) :
    (scatter (d t x) (v t x)).2.1 = issued d v t x := by
  dsimp [issued, scatter]
  rw [h.1]

variable (run : Runs d v)
include run

theorem left {t x} (h : Pass d v t (x-1)) :
    (v (t+1) x).1.1 = issued d v t (x-1) := by
  rw [run t]
  exact both d v h

theorem right (t x) : (v (t+1) x).2.1 = issued d v t (x+1) := by
  rw [run t]; rfl

/-- The only passes needed are those on the two intervening paths. -/
theorem shape {t x} (c : Pass d v t x) (l : Pass d v (t+1) (x-1)) :
    v (t+2) x = records (issued d v (t+1) (x-1)) (issued d v (t+1) (x+1)) (issued d v t x) := by
  refine Prod.ext (Prod.ext (left d v run l) ?_) (Prod.ext (right d v run _ _) ?_)
  · rw [run (t+1)]
    change (v (t+1) (x-1)).2.1 = issued d v t x
    rw [right d v run, Int.sub_add_cancel]
  · rw [run (t+1)]
    change (v (t+1) (x+1)).1.1 = issued d v t x
    simpa using left d v run (x := x+1) (by simpa using c)

def WaveAt (w : World) (t : Nat) (x : Int) : Prop :=
  w (t+2) x = square (w t x) (w (t+1) (x+1)) (w (t+1) (x-1))

theorem wave {t x} (c : Pass d v t x) (l : Pass d v (t+1) (x-1))
    (p : Pass d v (t+2) x) : WaveAt (issued d v) t x := by
  have e := passed_wave (d (t+2) x) (kick (v (t+2) x)) (v (t+2) x).1.2 p.2
  change issued d v (t+2) x = _ at e
  unfold WaveAt
  rw [e, shape d v run c l]
  have comm : ∀ a b : K, plus a b = plus b a := by
    intro a b
    exact Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _)
  simp only [square, kick, records, comm (issued d v (t+1) (x-1))]

def rewind : Nat → Slice → Slice
  | 0, f => f
  | t+1, f => rewind t (retreat (d t) f)

theorem initial (n : Nat) (f : Slice) (x : Int)
    (h : ∀ y, x - n ≤ y → y ≤ x + n → v n y = f y) :
    v 0 x = rewind d n f x := by
  induction n generalizing f with
  | zero => exact h x (by omega) (by omega)
  | succ n ih =>
    apply ih (retreat (d n) f)
    intro y lo hi
    have e : v n = retreat (d n) (v (n+1)) := by rw [run n, back]
    conv => lhs; rw [e]
    simp only [retreat, flight, h (y-1) (by omega) (by omega), h (y+1) (by omega) (by omega)]

def prepare (w : World) : Slice := rewind d 4
  (fun x => records (w 3 (x-1)) (w 3 (x+1)) (w 2 x))

/-- An arbitrary initial record, including an adversarial one, is
fixed by matching just two dates of issuance in a finite neighborhood. -/
theorem four (w : World) (x : Int)
    (pass : ∀ y, x-5 ≤ y → y ≤ x+5 → Pass d v 2 y ∧ Pass d v 3 y)
    (eq : ∀ y, x-5 ≤ y → y ≤ x+5 → issued d v 2 y = w 2 y ∧ issued d v 3 y = w 3 y) :
    v 0 x = prepare d w x := by
  apply initial d v run 4
  intro y lo hi
  rw [shape d v run (pass y (by omega) (by omega)).1
    (pass (y-1) (by omega) (by omega)).2]
  rw [(eq y (by omega) (by omega)).1, (eq (y-1) (by omega) (by omega)).2,
    (eq (y+1) (by omega) (by omega)).2]

end Line
end Distinctions.Observer.WitnessGas.Echo
