module

public import Distinctions.Observer.WitnessMergeShield

@[expose] public section

/-!
# From the reversible code to the block law

Only the inverse reach needs to be supplied. Empty sites stay empty
at every date, even if the binary table is sensitive to orientation.
-/

namespace Distinctions.Observer.WitnessMerge.Shield

open Seven
variable {I : Type} {b : Nat}

def blocks (s : State (I × Fin b)) : I → Block b :=
  fun i j => (s.1 (i,j),s.2 (i,j))

def flatten (x : I → Block b) : State (I × Fin b) :=
  (fun p => (x p.1 p.2).1,fun p => (x p.1 p.2).2)

theorem pack (x : I → Block b) : blocks (flatten x) = x := rfl
theorem unpack (s : State (I × Fin b)) : flatten (blocks s) = s := rfl

variable (G : Gates (I × Fin b))

/-- An inverse may use every label and public datum in its block. -/
structure Readback (G : Gates (I × Fin b)) where
  center : Fin b
  read : I → Block b → Cell
  radius : ∀ y i, read i (blocks y i) = blocks (untick G y) i center

variable (R : Readback G)

def compiler (R : Readback G) : Law I b where
  step y := blocks (tick G (flatten y))
  inj := by
    intro x y same
    have h : tick G (flatten x) = tick G (flatten y) := congrArg flatten same
    have e := congrArg (untick G) h
    rw [(tick_inverse G _).1,(tick_inverse G _).1] at e
    exact congrArg blocks e
  update _ _ _ := rfl
  center := R.center
  back := R.read
  recover := by
    intro y i
    rw [R.radius, (tick_inverse G _).1]
    rfl

theorem vacant {J : Type} (g : Gates J) (r : Colors J) (u c : Bits J)
    (hu : allowed r u) (hc : allowed r c) (j : J) (empty : r j = 0) (n : Nat) :
    (iterate (tick g) (encode r u c) n).1 j = 0 := by
  induction n generalizing r u c with
  | zero =>
    change publicBit (r j) (c j) = 0
    simp [publicBit, empty]
  | succ n ih =>
    have first {A : Type} (f : A → A) (x : A) (k : Nat) :
        iterate f x (k+1) = iterate f (f x) k := by
      induction k with
      | zero => rfl
      | succ k h => exact congrArg f h
    rw [first, tick_encoded g r u c hu hc]
    apply ih (reflect r) c _ (reflect_allowed hc) (reflect_allowed (op_allowed g false hc hu))
    rw [reflect,empty]
    rfl

def colorsOf (x : I → Input b) : Colors (I × Fin b) := fun k => x k.1 k.2

theorem bridge (x : I → Input b) (k : Nat) :
    run (compiler G R) k x = blocks (iterate (tick G) (colorsOf x,fun _ => 0) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change blocks (tick G (flatten (run (compiler G R) k x))) = _
    rw [ih, unpack]
    rfl

theorem protects : Protected (compiler G R) := by
  intro n x i j clean
  rw [bridge, ← (launch (colorsOf x)).2]
  exact vacant G (colorsOf x) _ _ (launch (colorsOf x)).1 (launch (colorsOf x)).1 (i,j) clean n

end Distinctions.Observer.WitnessMerge.Shield
