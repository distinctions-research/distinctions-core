module

public import Distinctions.Observer.WitnessTurnEcho
public import Mathlib.Algebra.Group.Prod

@[expose] public section

/-!
# Restoration with the reference left attached

The two coefficients can themselves be vectors in a reference space.
All four imprints act on the same qubit. Intermediate straight
passages have identity action on that job.
-/
namespace Distinctions.Observer.WitnessTurn.Echo
local infixl:65 " ⊞ " => add
variable {V : Type} [InvolutiveNeg V]

abbrev turn (a : Color) := a = 1 ∨ a = 2

def imprint (a : Color) (x : V × V) : V × V :=
  if a = 1 then (x.2,x.1) else if a = 2 then (x.1,-x.2) else x

def returns (a b c d : Color) (x : V × V) :=
  let y := imprint d (imprint c (imprint b (imprint a x)))
  y = x ∨ y = -x

theorem four_imprints {a b c d : Color} (ha : turn a) (hb : turn b) (hc : turn c)
    (law : c ⊞ b = d ⊞ a) (x : V × V) : turn d ∧ returns a b c d x := by
  have f : ∀ i j k l : Color, k ⊞ j = l ⊞ i → l = k ⊞ j ⊞ i := by decide
  have eq := f _ _ _ _ law
  rw [eq]
  rcases x with ⟨u,v⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  all_goals
    simp [returns,imprint,turn,
      show (1:Color) ⊞ 1 = 0 from rfl, show (2:Color) ⊞ 2 = 0 from rfl,
      show (1:Color) ⊞ 2 = 3 from rfl, show (2:Color) ⊞ 1 = 3 from rfl,
      show (3:Color) ⊞ 1 = 2 from rfl, show (3:Color) ⊞ 2 = 1 from rfl,
      show (0:Color) ⊞ 1 = 1 from rfl, show (0:Color) ⊞ 2 = 2 from rfl]

theorem restoration {p : Route.Patch} {u : Nat → Nat → Color} {d : Nat}
    (wire : Route.Wired p u d) (q : Route.Qualifies (Route.flags p) d)
    (n : Nat) (eq : d = 2^(n+1)) (x : V × V) :
    turn (p d 0).1 ∧ returns (p d (2*d+d)).1 (p 0 (2*d)).1 (p 0 0).1 (p d 0).1 x := by
  exact four_imprints (of_decide_eq_true q.launch) (of_decide_eq_true q.left)
    (of_decide_eq_true q.depart) (doubling_echo wire n eq) x

end Distinctions.Observer.WitnessTurn.Echo
