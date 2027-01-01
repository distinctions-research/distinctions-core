module

public import CollisionWave

@[expose] public section

/-!
# From a relative phase to spreading classical records

Both branches carry the same two extra presence markers. An occupied
track can carry color zero. After motion, co-located markers trigger a
Hadamard in the two-dimensional subspace spanned by 000 and 111 at that
site. The other six local basis vectors are fixed. The marker positions
are part of the state. The law never receives the time or launch width.

We track the two basis trajectories and integer amplitude numerators.
A Hadamard multiplies the common denominator by sqrt(2). The recurrence
represents the specified coherent sector. The contact lemmas show that
the two trajectories have identical exterior and exactly the required
local words when the mixing operation is applied.
-/

namespace Collision.Amplify
open Wave

abbrev Pair := Int × Int

def mix (a : Pair) : Pair := (a.1 + a.2, a.1 - a.2)

def dot (a b : Pair) : Int := a.1*b.1 + a.2*b.2

theorem twice (a : Pair) : mix (mix a) = (2*a.1, 2*a.2) := by
  apply Prod.ext <;> simp [mix] <;> omega

theorem preserves_inner_product (a b : Pair) :
    dot (mix a) (mix b) = 2 * dot a b := by
  simp only [dot, mix, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

def input (minus : Bool) : Pair := (1, if minus then -1 else 1)
def result (minus : Bool) : Pair := if minus then (0,2) else (2,0)

theorem decode (s : Bool) : mix (input s) = result s := by cases s <;> rfl

theorem encode (s : Bool) : mix (result s) = (2, if s then -2 else 2) := by
  cases s <;> rfl

structure Signals where
  east : Int
  west : Int
  words : Bool → State
  nums : Pair
  /-- The common denominator is sqrt(2) raised to this exponent. -/
  scale : Nat

def launch (d : Nat) (s : Bool) : Signals :=
  ⟨-(d : Int), d, profile d, input s, 1⟩

def tick (a : Signals) : Signals :=
  let e := a.east+1
  let w := a.west-1
  let hit := decide (e = w)
  ⟨e,w,fun b => step (a.words b), if hit then mix a.nums else a.nums,
   if hit then a.scale+1 else a.scale⟩

def evolve : Nat → Signals → Signals
  | 0, x => x
  | t+1, x => tick (evolve t x)

def front (d t : Nat) (s : Bool) : Signals :=
  ⟨(t : Int)-d, (d : Int)-t, profile ((d : Int)-t),
    if d ≤ t then result s else input s, if d ≤ t then 2 else 1⟩

theorem history (d : Nat) (pos : 0 < d) (s : Bool) (t : Nat) :
    evolve t (launch d s) = front d t s := by
  induction t with
  | zero => simp [evolve, launch, front, Nat.not_le.mpr pos]
  | succ t ih =>
    have e : (t : Int) - d + 1 = ↑(t+1) - (d:Int) := by omega
    have w : (d : Int) - t - 1 = (d : Int) - ↑(t+1) := by omega
    rw [evolve,ih]
    simp only [front, tick, e, w, moves]
    by_cases now : d = t+1
    · have hit : (↑(t+1) : Int) - d = ↑d - (↑(t+1) : Int) := by omega
      simp only [hit, decide_true, ite_true, ite_eq_left (show d ≤ t+1 by omega),
        ite_eq_right (show ¬d ≤ t by omega),decode]
    · have away : (↑(t+1) : Int) - d ≠ ↑d - (↑(t+1) : Int) := by omega
      have same : d ≤ t+1 ↔ d ≤ t := by omega
      simp only [away, decide_false, Bool.false_eq_true, ite_false, same]

theorem only_meeting (d : Nat) (pos : 0 < d) (s : Bool) (t : Nat) :
    (evolve t (launch d s)).east = (evolve t (launch d s)).west ↔ t = d := by
  rw [history d pos]
  simp only [front]
  omega

/-- On the sole trigger the mixer is a local operation, even though
the trajectory labels stand for entire words. -/
theorem local_at_meeting (d : Nat) (pos : 0 < d) (s : Bool) :
    let a := evolve d (launch d s)
    a.east = 0 ∧ a.west = 0 ∧
    (∀ b g, a.words b (0,g) = b) ∧
    (∀ b i g, i ≠ 0 → a.words b (i,g) = false) := by
  rw [history d pos]
  simp only [front, Int.sub_self]
  refine ⟨trivial,trivial,?_,?_⟩
  · intro b g
    cases g <;> simp [profile]
  · intro b i g hi
    cases g <;> simp [profile,hi] <;> intros <;> omega

/-- After the contact exactly one numerator remains, equal to 2 with
denominator 2. The surviving branch is the input sign. -/
theorem outgoing (d : Nat) (pos : 0 < d) (s : Bool) (t : Nat) (late : d ≤ t) :
    let a := evolve t (launch d s)
    a.nums = result s ∧ a.scale = 2 ∧ a.words s = profile (↑d-↑t) s := by
  rw [history d pos]
  simp [front,late]

/-- With either incoming sign, the output is now a basis word. Every
site within the growing interval distinguishes the incoming signs. -/
theorem expanding_record (d : Nat) (pos : 0 < d) (t : Nat) (late : d ≤ t) (i : Int) :
    (∃ g : Track, (evolve t (launch d false)).words false (i,g) ≠
      (evolve t (launch d true)).words true (i,g)) ↔
      (↑d : Int) - ↑t ≤ i ∧ i ≤ (↑t : Int) - ↑d := by
  rw [(outgoing d pos false t late).2.2,(outgoing d pos true t late).2.2,record]
  unfold live
  omega

end Collision.Amplify
