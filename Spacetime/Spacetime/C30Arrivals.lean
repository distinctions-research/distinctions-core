module

public import Std

@[expose] public section

/-!
  C30. Physical bit permutations in the borrow/return sweep, arbitrary list
  length, and a few finite identities from the interface calculation.  Lists
  specify the inputs of a completed path, never a count given to the device.
-/
namespace Arrivals
abbrev B := Bool
def up (x y : B) := (x ^^ y, x)
def back (x y : B) := (y, x ^^ y)
def endGate (x y : B) := (x ^^ y, y)
def pass (x y : B) := (y,x)
def request (c b : B) := b ^^ c

theorem undo (x y : B) :
    back (up x y).1 (up x y).2 = (x,y) ∧
    up (back x y).1 (back x y).2 = (x,y) ∧
    endGate (endGate x y).1 (endGate x y).2 = (x,y) := by
  cases x <;> cases y <;> decide

-- E positions are repaid from the right after reaching the turn.
def borrowers (a c : B) : List B → B × List B × B
  | [] => ((up a c).1, [], (up a c).2)
  | b :: bs =>
    let u := up a b
    let (q, ws, z) := borrowers u.2 c bs
    let v := back u.1 q
    (v.1, v.2 :: ws, z)

theorem oneReturn (a b c : B) :
    back (up a b).1 (up a c).1 = ((up a c).1, request c b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem returns (a c : B) (bs : List B) :
    borrowers a c bs = ((up a c).1, bs.map (request c), a) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [borrowers, show (up a b).2 = a from rfl, ih, oneReturn]
    rfl

-- S travels through the repaid positions by physical exchanges.
def carry (q z : B) : List B → List B
  | [] => [(endGate q z).1, (endGate q z).2]
  | w :: ws => (pass q w).1 :: carry (pass q w).2 z ws

theorem farEnd (a c : B) :
    endGate (up a c).1 a = (c, a) := by
  cases a <;> cases c <;> decide

theorem transfer (a c : B) (ws : List B) :
    carry (up a c).1 a ws = ws ++ [c,a] := by
  induction ws with
  | nil => simp [carry, farEnd]
  | cons w ws ih => exact congrArg (List.cons w) ih

def roundTrip (a b c : B) (bs : List B) :=
  let u := up a b
  let (q, ws, z) := borrowers u.2 c bs
  let v := endGate u.1 q
  v.1 :: carry v.2 z ws

theorem nearEnd (a b c : B) :
    endGate (up a b).1 (up a c).1 = (request c b, (up a c).1) := by
  cases a <;> cases b <;> cases c <;> decide

theorem complete (a b c : B) (bs : List B) :
    roundTrip a b c bs = (b :: bs).map (request c) ++ [c,a] := by
  simp only [roundTrip, show (up a b).2 = a from rfl, returns, nearEnd, transfer]
  rfl

theorem miss (a b c : B) :
    (up a b).1 = request c b ↔ a = c := by
  cases a <;> cases b <;> cases c <;> decide

-- Local prerequisites of a box give equal incoming indices in the bulk.
def stage (i j : Nat) := (i+j) % 4  -- zero-based coordinates
theorem indexRule (i j : Nat) :
    (stage i (j+1)+1)%4 = stage (i+1) (j+1) ∧
    (stage (i+1) j+1)%4 = stage (i+1) (j+1) := by
  unfold stage
  omega

theorem diamond (i j : Nat) (h : stage i j = 0) :
    stage (i+1) j = 1 ∧ stage i (j+1) = 1 ∧
    stage (i+1) (j+1) = 2 ∧ stage (i+2) (j+1) = 3 ∧
    stage (i+1) (j+2) = 3 ∧ stage (i+3) (j+1) = 0 ∧ stage (i+1) (j+3) = 0 := by
  unfold stage at *
  omega

theorem clockLoss (s u adjacent : Rat) :
    (s+u)^2 - (s^2+u^2+2*s*u*adjacent) = s*u*(2-2*adjacent) := by
  grind

theorem symmetricCost (r m1 m2 : Rat)
    (h : m1 = r) (j : m2 - m1 = 2*(3*r+1)) :
    r + r*(2*m1+1) + 2*m2+3*m1+1 = 2*r^2 + 19*r + 5 := by
  grind
end Arrivals

#print axioms Arrivals.undo
#print axioms Arrivals.oneReturn
#print axioms Arrivals.returns
#print axioms Arrivals.farEnd
#print axioms Arrivals.transfer
#print axioms Arrivals.nearEnd
#print axioms Arrivals.complete
#print axioms Arrivals.miss
#print axioms Arrivals.indexRule
#print axioms Arrivals.diamond
#print axioms Arrivals.clockLoss
#print axioms Arrivals.symmetricCost
