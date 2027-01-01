module

public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Two ways around one conserved visit

In order, the registers are the control, the occupied intermediary,
and the receiver. Each elementary move is its own inverse. The two
circuits induce the same permutation on the full computational basis.
-/

namespace Distinctions.Observer.AccessVisit

abbrev Bits := Bool × Bool × Bool

def write (s : Bits) : Bits := (s.1,s.1 ^^ s.2.1,s.2.2)
def read (s : Bits) : Bits := (s.1,s.2.1,s.2.1 ^^ s.2.2)
def swap (s : Bits) : Bits := (s.2.1,s.1,s.2.2)
def target (s : Bits) : Bits := (s.1,s.2.1,s.1 ^^ s.2.2)

theorem elementary :
    Function.Involutive write ∧ Function.Involutive read ∧ Function.Involutive swap := by
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨a,b,c⟩ <;> cases a <;> cases b <;> cases c <;> rfl

/-- Let the receiver visit twice. -/
theorem second_visit : ∀ s, write (read (write (read s))) = target s := by
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

/-- Let the control leave its original register at the middle cut. -/
theorem temporary_swap : ∀ s, swap (read (swap s)) = target s := by
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

end Distinctions.Observer.AccessVisit
