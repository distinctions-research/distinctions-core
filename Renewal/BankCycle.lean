module

public import Recharge

@[expose] public section

/-!
# A closed population cycle with a visible arrow

Four members take turns. The first contact repairs C. The second
disagrees and toggles C back. C then becomes a reader and recovers
its local charge. All four members, including their batteries, return
to their starting states. One outgoing pair has unequal bits.

The three offers witness the possibility and the reversal odds.
They are not a protocol required by the stochastic population.
-/

namespace Collision.Bank
structure Four where
  a : Cell
  b : Cell
  c : Cell
  d : Cell
  deriving DecidableEq

def fresh (s q : Bool) : Cell := ⟨⟨s,q⟩,false⟩
def same : Pair := (false,false)
def different : Pair := (false,true)

def first (z : Four) :=
  let s := hit ⟨z.a,z.b,z.c,same,same⟩
  Four.mk s.left s.right s.target z.d

def second (z : Four) :=
  let s := hit ⟨z.a,z.d,z.c,same,same⟩
  Four.mk s.left z.b s.target s.right

def third (z : Four) (p : Pair) :=
  let s := hit ⟨z.c,z.a,z.b,p,same⟩
  Four.mk s.right s.target s.left z.d

def start (s u v w t : Bool) :=
  Four.mk (fresh s u) (fresh s v) (fresh (!s) w) (fresh (!s) t)

theorem complete (s u v w t : Bool) :
    let a := start s u v w t
    let b := first a
    let c := second b
    b.c.data.report = s ∧ b.c.localBit = true ∧
    c.c.data.report = !s ∧ c.c.localBit = true ∧
    third c same = a ∧ third a different = c ∧ second c = b ∧ first b = a := by
  decide +revert

theorem audit (s u v w t : Bool) :
    let a := start s u v w t
    let b := first a
    let c := second b
    let e := Scene.mk a.a a.b a.c same same
    let f := Scene.mk b.a b.d b.c same same
    let g := Scene.mk c.c c.a c.b same same
    (hit e).rawL = same ∧ (hit e).rawR = same ∧
    (hit f).rawL = same ∧ (hit f).rawR = same ∧
    (hit g).rawL = different ∧ (hit g).rawR = same ∧
    charged e + charged f + charged g = 1 ∧
    performed e + performed f + performed g = 1 := by
  decide +revert

theorem odds :
    mass 9 1 same ^ 6 = 9 * (mass 9 1 same ^ 5 * mass 9 1 different) := by decide

end Collision.Bank
