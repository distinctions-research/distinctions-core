module

public import Distinctions.Observer.ReturnCarrierQubits

@[expose] public section

/-!
# Finish an interrupted exchange without a reset

Write a for the angle of each solo contact and x for either leg of the
overlap. A nonnegative pulse can implement an inverse if its central
component is accounted for. The central angles of the two corrections
add to a period. The first solo angle then remains available for delivery.
-/

noncomputable section
namespace Distinctions.Observer.ReturnCarrier
open Complex Real

/-- The old encounter. The rightmost pulse acts first. -/
def interrupted (a x : ℝ) : Gate := pulse B a * pulse (A + B) x * pulse A a

/-- First correction, with positive pair angles when a is positive. -/
def soloFix (a : ℝ) : Gate := pulse (angles (4*a/3) (a/3) (4*a/3)) 1

/-- Second correction, with positive pair angles when x is positive. -/
def jointFix (x : ℝ) : Gate := pulse (angles (5*x/3) (5*x/3) (8*x/3)) 1

def finish (a x : ℝ) : Gate := pulse A (2*x) * jointFix x * soloFix a

theorem resolve_solo (a : ℝ) :
    soloFix a = pulse K (4*a/3) * pulse B (-a) := by
  rw [← resolve withB, soloFix, angles, K]
  congr 1
  push_cast
  module

theorem resolve_joint (x : ℝ) :
    jointFix x = pulse K (8*x/3) * pulse (A+B) (-x) := by
  rw [← resolve (withA.add_right withB), jointFix, angles, K]
  congr 1
  push_cast
  module

theorem cancel_pair (a x : ℝ) (h : a + 2*x = π / 2) :
    (jointFix x * soloFix a) * (pulse B a * pulse (A+B) x) = 1 := by
  have close : 8*x/3 + 4*a/3 = 2 * π / 3 := by
    rw [show π = 2 * (a + 2*x) by rw [h]; ring]
    ring
  have slide := (pulse_commute (withA.add_right withB) (4*a/3) (-x)).symm
  rw [resolve_joint, resolve_solo, mul_assoc (pulse K (8*x/3)), ← mul_assoc _ (pulse K (4*a/3)),
    slide.eq, mul_assoc (pulse K (4*a/3)), ← mul_assoc (pulse K (8*x/3)),
    ← pulse_add, close, period, one_mul,
    mul_assoc, ← mul_assoc (pulse B (-a)), pulse_undo, one_mul, pulse_undo]

/-- Every input amplitude reaches its prescribed output, up to the same phase. -/
theorem complete (a x : ℝ) (h : a + 2*x = π / 2) :
    finish a x * interrupted a x = (-I) • A := by
  rw [finish, interrupted, mul_assoc (pulse A (2*x)), mul_assoc (pulse A (2*x)),
    ← mul_assoc (jointFix x * soloFix a), cancel_pair a x h, one_mul, ← pulse_add,
    add_comm, h, quarter]

/-- The reverse traversal of the same six intervals gives the same swap. -/
theorem complete_reverse (a x : ℝ) (h : a + 2*x = π / 2) :
    (pulse A a * pulse (A+B) x * pulse B a) * (soloFix a * jointFix x * pulse A (2*x))
      = (-I) • A := by
  have close : 4*a/3 + 8*x/3 = 2 * π / 3 := by
    rw [show π = 2 * (a + 2*x) by rw [h]; ring]
    ring
  have sb := (pulse_commute withB (4*a/3) (-a)).eq
  have sj := (pulse_commute (withA.add_right withB) (8*x/3) (-x)).eq
  have sj' := (pulse_commute (withA.add_right withB) (4*a/3) (-x)).eq
  have undo (H : Gate) (s : ℝ) : pulse H s * pulse H (-s) = 1 := by
    rw [← pulse_add, add_neg_cancel, pulse_zero]
  have aux : (pulse (A+B) x * pulse B a) * (soloFix a * jointFix x) = 1 := by
    rw [resolve_solo, resolve_joint, sb, sj, mul_assoc (pulse B (-a)),
      ← mul_assoc (pulse K (4*a/3)), sj', mul_assoc (pulse (A+B) (-x)),
      ← pulse_add, close, period, mul_one, mul_assoc, ← mul_assoc (pulse B a),
      undo, one_mul, undo]
  rw [mul_assoc (pulse A a), ← mul_assoc _ _ (pulse A (2*x)), mul_assoc (pulse A a) _ (soloFix a * jointFix x), aux,
    mul_one, ← pulse_add, h, quarter]

/-- A full state, at arbitrary values of the third carrier, is exchanged. -/
theorem exchange (a x : ℝ) (h : a + 2*x = π / 2) (v : State) (i j k : Bool) :
    finish a x (interrupted a x v) (i,j,k) = -I * v (j,i,k) := by
  rw [← ContinuousLinearMap.mul_apply, complete a x h]
  rfl

end Distinctions.Observer.ReturnCarrier
