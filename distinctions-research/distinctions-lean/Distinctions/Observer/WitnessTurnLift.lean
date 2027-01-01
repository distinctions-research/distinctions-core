module

public import Distinctions.Observer.WitnessTurnRoute
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Turn a scalar perturbation into a physical patch

Encode one as the even word 11. The private register and incoming control
are two- and three-visit sums. The neighbor equation is precisely what
connects the second sum at one site to the first sum at the preceding site.
-/
namespace Distinctions.Observer.WitnessTurn.Route
local infixl:65 " ⊞ " => add
abbrev Stream := ℕ → ℕ → ZMod 2

def doubleBit (x : ZMod 2) : Color := if x = 0 then 0 else 3

def lift (f : Stream) : Patch := fun j t =>
  (doubleBit (f j t), doubleBit (f j t + f j (t+1)))

def input (f : Stream) (j t : ℕ) := doubleBit (f j t + f j (t+1) + f j (t+2))

theorem lift_patch (d : ℕ) (f : Stream)
    (law : ∀ j, j < d → ∀ t, f j t + f j (t+1) =
      f (j+1) t + f (j+1) (t+1) + f (j+1) (t+2))
    (odd : f d (2*d+d) + f 0 (2*d) + (f 0 0 + f d 0) = 1) :
    Wired (lift f) (input f) d ∧ Invisible (lift f) d ∧ word (lift f) d = 3 := by
  refine ⟨⟨?_,?_⟩,Invisible.all ?_,?_⟩
  · intro j _ t _
    have e : ∀ a b c : ZMod 2,
        Four.step (doubleBit (a+b+c)) (doubleBit b,doubleBit (b+c)) =
          (doubleBit a,doubleBit (a+b)) := by decide
    exact e (f j t) (f j (t+1)) (f j (t+2))
  · intro j h t _
    exact congrArg doubleBit (law j h t).symm
  · intro j t
    exact (show ∀ a, turns (doubleBit a) = false by decide) (f j t)
  · have sum : ∀ a b, doubleBit a ⊞ doubleBit b = doubleBit (a+b) := by decide
    simp only [word,lift,sum,odd]
    rfl

end Distinctions.Observer.WitnessTurn.Route
