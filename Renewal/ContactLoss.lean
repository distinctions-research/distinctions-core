module

public import Recharge

@[expose] public section

/-!
# Losing one particular edit in a population with delayed cells

Keep the payload fixed and compare the two actual, reversed edits
with positive readers. Couple subsequent calls by identical addresses
and incoming pairs. The two tagged reports merge at a mixed target
hit. The next time the tag reads, even its cell merges. Only the
departing pair then carries the original distinction.
-/

namespace ContactLoss
open Collision Collision.Bank

def tagged (report bit key : Bool) : Cell := ⟨⟨report, key ^^ report⟩,bit⟩

def asTarget (z : Cell) (a b : Bool) : Cell :=
  let next := contact a b z.data z.localBit
  ⟨next.1,next.2⟩

theorem target_hit (s : Scene) : (hit s).target =
    asTarget s.target s.left.data.report s.right.data.report := rfl

theorem code (s u k : Bool) : payload (tagged s u k).data = k := by decide +revert

theorem entry (s k : Bool) :
    asTarget (tagged (!s) (!s) k) true true = tagged s s k ∧
    signed true true (tagged (!s) (!s) k).data (!s) = heading s := by
  decide +revert

theorem mix (s k r : Bool) : asTarget (tagged s s k) r (!r) = tagged false s k := by
  decide +revert

def residents (s : Scene) := (s.left,s.right,s.target)

/-- Both other residents are unchanged between the two experiments
when the tag acts as target. All three outgoing residents are identical
when the tag next reads, even with arbitrary intervening changes to the
other two participants. -/
theorem mixed_hit (s : Scene) (k b : Bool)
    (opp : s.right.data.report = !s.left.data.report) :
    residents (hit {s with target := tagged b b k}) =
      ((hit s).left,(hit s).right,tagged false b k) := by
  change ((hit s).left,(hit s).right,
    asTarget _ s.left.data.report s.right.data.report) = _
  rw [opp,mix]

theorem read_left (s : Scene) (k : Bool) :
    residents (hit {s with left := tagged false false k}) =
    residents (hit {s with left := tagged false true k}) := rfl

theorem read_right (s : Scene) (k : Bool) :
    residents (hit {s with right := tagged false false k}) =
    residents (hit {s with right := tagged false true k}) := rfl

theorem outside_left (s : Scene) (k b : Bool) :
    parity (hit {s with left := tagged false b k}).rawL = b :=
  (parity_swap b s.rawL).2.1

theorem outside_right (s : Scene) (k b : Bool) :
    parity (hit {s with right := tagged false b k}).rawR = b :=
  (parity_swap b s.rawR).2.1

/-- The initial 9999 other members include at least 6999 reports
of one sign and at least 499 of the other. Preceding unrelated calls
can change the counts by at most one each. -/
theorem mixed_probability {x y t : Nat} (a : 6999 ≤ x+t) (b : 499 ≤ y+t) (time : t < 200) :
    9999*9998 < 25*(2*x*y) := by
  have h := Nat.mul_le_mul (show 6800 ≤ x by omega) (show 300 ≤ y by omega)
  rw [Nat.mul_assoc 2]
  omega

theorem first_wait : 18*(9997:Nat)^200 < 17*10000^200 := by decide +kernel

theorem second_wait :
    4*(9997:Nat)^1000 < 3*10000^1000 ∧ 10*3^9 < (4:Nat)^9 := by decide +kernel

/-- Part one has probability above (1/18)(1/3)(1/25).
Part two has probability above (9/10)(2/3). The floor on equal-prior
decision error is half their product, namely 1/4500. -/
theorem loss_margin :
    (18*3*25*10*3*2 : Nat) = 4500*(9*2) ∧
    (154472:Nat)*4500 < 10^9 ∧ 200+9*1000 = (9200:Nat) := by decide

def wrong (b c : Bool) : Nat := if b = c then 0 else 1

theorem equal_outputs {V : Type} (test : V → Bool) {x y : V} (same : x = y) :
    wrong true (test x) + wrong false (test y) = 1 := by
  subst y
  cases e : test x <;> simp [wrong,e]

theorem common_future {V U : Type} (step : V → U → V) (inputs : List U) {x y : V}
    (same : x = y) : inputs.foldl step x = inputs.foldl step y := by rw [same]

end ContactLoss
