module

public import Std

@[expose] public section

/-! RH20 relay. Local basis-state implications only. -/
namespace ReturnHome20.Relay

/-- True encodes an X eigenvalue of negative sign. -/
structure Slot where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def turn (u : Slot) : Bool := u.a ^^ u.b
def came (v : Slot) : Bool := v.b ^^ v.c
def forward (u v : Slot) : Slot × Slot :=
  (⟨v.a, v.b, u.c⟩, ⟨v.c, u.a, u.b⟩)
def backward (u v : Slot) : Slot × Slot :=
  (⟨v.b, v.c, u.c⟩, ⟨u.a, u.b, v.a⟩)
def sign (a : Bool) : Int := if a then -1 else 1

theorem reverse (u v : Slot) :
    backward (forward u v).1 (forward u v).2 = (u,v) := rfl
theorem back_forward (u v : Slot) :
    forward (backward u v).1 (backward u v).2 = (u,v) := rfl
theorem accepted (u v : Slot) :
    came (forward u v).2 = turn u := rfl
theorem transfer (u v : Slot) :
    ((forward u v).1.a, (forward u v).1.b) = (v.a, v.b) := rfl
theorem nextTurn (u v : Slot) :
    turn (forward u v).2 = (v.c ^^ u.a) := rfl
theorem secondTurn (u v w : Slot) :
    turn (forward (forward u v).2 w).2 = (w.c ^^ v.c) := rfl
theorem replaceBoth (u v w : Slot) :
    let active := (forward (forward u v).2 w).2
    (active.a,active.b) = (w.c,v.c) := rfl
theorem arms : ∀ a b s : Bool,
    sign a + sign s * sign b =
      (if (a ^^ b) = s then 2 * sign a else 0) := by decide
theorem sensitivity : ∀ a b : Bool, (a ^^ b) ≠ ((!a) ^^ b) := by decide

#print axioms reverse
#print axioms back_forward
#print axioms accepted
#print axioms transfer
#print axioms nextTurn
#print axioms secondTurn
#print axioms replaceBoth
#print axioms arms
#print axioms sensitivity

end ReturnHome20.Relay
