module

public import Std

@[expose] public section

/-!
C30 / Recursion, Many §§08A–08C.  Live relative requests.

This proof is about the exact action on basis labels.  The inputs can be any
group. No commutativity, cardinality, decidable equality or enumeration is used.
The first member is stored separately and a list stores the remaining members
newest first. In a frame the same order places the next relation to be decoded
at the head. The oldest relation sits at the opposite physical end (L).

Main results:
* coupledPhysical and coupledPermutation identify the two-group operation
  on the entire basis and prove its inverse in both directions.
* liveHistory covers any finite number of interleaved reads and returns.
* restoredFault detects an altered control even after exact restoration.
* Perm.concrete verifies order dependence using two swaps of three labels.

The list recursion describes a proof by the length of an actual contact history.
The local gates do not take that length as an argument. The assumptions are a
lawful group and the specified order of contacts. No stochastic convergence,
Hilbert-space semantics or entanglement bound is formalized here.
-/

namespace Relative

universe u

class GroupLaw (G : Type u) where
  mul : G → G → G
  inv : G → G
  unit : G
  assoc (a b c : G) : mul (mul a b) c = mul a (mul b c)
  one_mul (a : G) : mul unit a = a
  mul_one (a : G) : mul a unit = a
  inv_mul (a : G) : mul (inv a) a = unit
  mul_inv (a : G) : mul a (inv a) = unit

open GroupLaw
local infixl:70 " ◇ " => GroupLaw.mul

variable {G : Type u} [GroupLaw G]

def rel (x y : G) : G := inv x ◇ y

theorem recover (x y : G) : x ◇ rel x y = y := by
  unfold rel
  rw [← assoc, mul_inv, one_mul]

theorem uniqueRel (x d : G) : rel x (x ◇ d) = d := by
  unfold rel
  rw [← assoc, inv_mul, one_mul]

theorem invariant (h u v : G) : rel (h ◇ u) (h ◇ v) = rel u v := by
  calc
    _ = rel (h ◇ u) ((h ◇ u) ◇ rel u v) := by rw [assoc, recover]
    _ = _ := uniqueRel _ _

theorem cancelRight (a b x : G) (h : a ◇ x = b ◇ x) : a = b := by
  have hh := congrArg (fun t => t ◇ inv x) h
  simpa only [assoc, mul_inv, mul_one] using hh

/-- The three local gates on pairs, with the incoming leader on the left. -/
def opening (p : G × G) : G × G := (rel p.1 p.2, p.1)
def release (p : G × G) : G × G := (p.2, p.2 ◇ p.1)
def contact (p : G × G) : G × G := (p.2 ◇ p.1, p.2)
def undoContact (p : G × G) : G × G := (inv p.2 ◇ p.1, p.2)

theorem pairPermutation (p : G × G) :
    release (opening p) = p ∧ opening (release p) = p ∧
    undoContact (contact p) = p ∧ contact (undoContact p) = p := by
  rcases p with ⟨x, y⟩
  simp only [release, opening, contact, undoContact, recover, uniqueRel,
    ← assoc, mul_inv, inv_mul, one_mul, and_self]

/-- Delivery of y and transmission to x are outputs of the very same gate. -/
theorem oneReturn (g x y : G) :
    release ((opening (x, y)).1, g ◇ (opening (x, y)).2) =
      (g ◇ x, g ◇ y) := by
  simp only [release, opening, assoc, recover]

abbrev Frame (G : Type u) := List G × G
abbrev Jobs (G : Type u) := G × List G

def enroll (f : Frame G) (y : G) : Frame G :=
  let p := opening (f.2, y)
  (p.1 :: f.1, p.2)

def encode (x : G) : List G → Frame G
  | [] => ([], x)
  | y :: ys => enroll (encode x ys) y

def decode : List G → G → Jobs G
  | [], a => (a, [])
  | d :: ds, a =>
    let p := release (d, a)
    let t := decode ds p.1
    (t.1, p.2 :: t.2)

def finish (f : Frame G) : Jobs G := decode f.1 f.2
def act (g : G) (f : Frame G) : Frame G := (f.1, g ◇ f.2)
def pay (g x : G) (xs : List G) : Jobs G :=
  (g ◇ x, xs.map (fun y => g ◇ y))

theorem frameFormula (x : G) (xs : List G) :
    encode x xs = (xs.map (rel x), x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [encode, ih, enroll, opening, List.map_cons]

theorem allReturns (g x : G) (xs : List G) :
    finish (act g (encode x xs)) = pay g x xs := by
  simp only [finish, act, frameFormula, pay]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, decode, release, ih, assoc, recover]

theorem allReversible (x : G) (xs : List G) :
    finish (encode x xs) = (x, xs) := by
  simpa [finish, act, pay, one_mul] using allReturns unit x xs


theorem changeOrigin (h x : G) (xs : List G) :
    act h (encode x xs) = encode (h ◇ x) (xs.map (fun y => h ◇ y)) := by
  simp only [act, frameFormula, List.map_map, Function.comp_def, invariant]

/- A partial return. The number n indexes the prefix of a history in this
   proof. Each executed step is just release on the current adjacent pair. -/

def unwind : Nat → Frame G → Frame G × List G
  | 0, f => (f, [])
  | _ + 1, ([], a) => (([], a), [])
  | n + 1, (d :: ds, a) =>
    let p := release (d, a)
    let t := unwind n (ds, p.1)
    (t.1, p.2 :: t.2)

theorem intermediate (g x : G) (out pending : List G) :
    unwind out.length (act g (encode x (out ++ pending))) =
       (act g (encode x pending), out.map (fun y => g ◇ y)) := by
  simp only [act, frameFormula, List.map_append]
  induction out with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.cons_append, List.length_cons, unwind, release,
      assoc, recover, ih]

/- A right neighbor with at least two participants. Separating the leftmost
   relation exposes the physical input to the contact gate. No search for a
   last site and no default for an absent neighbor are part of the gate. -/

structure Exposed (G : Type u) where
  oldest : G
  later : List G
  leader : G
  deriving Repr

def pack (r : Exposed G) : Frame G :=
  (r.later ++ [r.oldest], r.leader)

def live (h u v : G) (later : List G) : Exposed G :=
  ⟨rel u v, later.map (rel u), h ◇ u⟩

theorem expose (h u v : G) (later : List G) :
    pack (live h u v later) = act h (encode u (later ++ [v])) := by
  simp only [pack, live, act, frameFormula, List.map_append, List.map_cons, List.map_nil]

theorem exposedAfterReturns (h u v : G) (out later : List G) :
    unwind out.length (act h (encode u (out ++ (later ++ [v])))) =
      (pack (live h u v later), out.map (fun y => h ◇ y)) := by
  rw [expose, intermediate]

/-- The right group's subsequent common action cannot change its relative control. -/
theorem liveStable (h u v : G) (later : List G) :
    live h u v later =
      live unit (h ◇ u) (h ◇ v) (later.map (fun y => h ◇ y)) := by
  simp only [live, invariant, one_mul, List.map_map, Function.comp_def]

def meet (left : Frame G) (right : Exposed G) : Frame G × Exposed G :=
  let p := contact (left.2, right.oldest)
  ((left.1, p.1), { right with oldest := p.2 })

theorem encounter (left : Frame G) (right : Exposed G) :
    meet left right = (act right.oldest left, right) := by
  rfl

/-- The other group is free to finish later. h describes its prior action.
    Taking h = unit also covers a growing neighbor that has never turned. -/
theorem twoGroups (x h u v : G) (xs later : List G) :
    let result := meet (encode x xs) (live h u v later)
    (finish result.1, finish (pack result.2)) =
      (pay (rel u v) x xs, pay h u (later ++ [v])) := by
  simp only [encounter, expose, allReturns]
  rfl

/-- The same control is available to another incoming group so long as it
    has not been consumed by the final release of the neighboring pair. -/
theorem stillAvailable (x h u v : G) (xs later : List G) :
    let result := meet (encode x xs) (live h u v later)
    (finish result.1, result.2) =
      (pay (rel u v) x xs, live h u v later) := by
  simp only [encounter, allReturns]
  rfl

/-- A group meeting a still-growing neighbor can finish while that neighbor
    adds an arbitrary number of members and later receives its own action. -/
theorem growLater (x u v k : G) (xs later extra : List G) :
    let result := meet (encode x xs) (live unit u v later)
    let grown := extra.foldr (fun y f => enroll f y) (pack result.2)
    (finish result.1, finish (act k grown)) =
      (pay (rel u v) x xs, pay k u (extra ++ (later ++ [v]))) := by
  have expand (more ys : List G) :
      more.foldr (fun y f => enroll f y) (encode u ys) = encode u (more ++ ys) := by
    induction more with
    | nil => rfl
    | cons y tail ih =>
      simp only [List.foldr_cons, List.cons_append, encode, ih]
  have ready : pack (live unit u v later) = encode u (later ++ [v]) := by
    rw [expose]
    simp [act, one_mul]
  simp only [encounter, ready, expand, allReturns]
  rfl


/- Causal controls. Apply a local change, read the changed register, and
   restore it. Even perfect restoration leaves the wrong individual action. -/

def perturb (a : G) (r : Exposed G) : Exposed G :=
  { r with oldest := a ◇ r.oldest }

theorem wrongRequest (a : G) (ha : a ≠ unit) (d x : G) :
    (a ◇ d) ◇ x ≠ d ◇ x := by
  intro bad
  apply ha
  exact cancelRight a unit d (by rw [one_mul]; exact cancelRight _ _ _ bad)

theorem restoredFault (x a : G) (xs : List G) (r : Exposed G) (ha : a ≠ unit) :
    let result := meet (encode x xs) (perturb a r)
    perturb (inv a) result.2 = r ∧
    finish result.1 = pay (a ◇ r.oldest) x xs ∧
    ∀ y : G, (a ◇ r.oldest) ◇ y ≠ r.oldest ◇ y := by
  simp only [encounter, allReturns, perturb, ← assoc, inv_mul, one_mul]
  exact ⟨True.intro, True.intro, wrongRequest a ha _⟩

/-- Distinct right-hand basis controls give distinct left-hand basis strings.
    Keeping just the first output already suffices to separate them. -/
theorem distinguishable (x : G) (xs : List G) (d e : G) :
    pay d x xs = pay e x xs ↔ d = e := by
  constructor
  · intro eq
    exact cancelRight d e x (congrArg Prod.fst eq)
  · intro eq
    rw [eq]

def run (j : Jobs G) (r : Exposed G) : Jobs G :=
  finish (meet (encode j.1 j.2) r).1

theorem runAction (j : Jobs G) (r : Exposed G) :
    run j r = pay r.oldest j.1 j.2 := by
  simp only [run, encounter, allReturns]

/-- Any requested action is available via the relative input (unit, d). -/
def supplier (d : G) : Exposed G := live unit unit d []

theorem supplierReads (d : G) : (supplier d).oldest = d := by
  change rel unit d = d
  simpa only [one_mul] using uniqueRel (unit : G) d

theorem orderDetected (a b : G) (j : Jobs G) (hab : a ◇ b ≠ b ◇ a) :
    run (run j (supplier b)) (supplier a) ≠
    run (run j (supplier a)) (supplier b) := by
  intro eq
  have first := congrArg Prod.fst eq
  simp only [runAction, supplierReads, pay, ← assoc] at first
  exact hab (cancelRight _ _ j.1 first)

/- A concrete instance. The permutations of three labels form the six-element
   request group in §08A. We exhibit two swaps and verify their order matters. -/

structure Perm (α : Type u) where
  fwd : α → α
  bwd : α → α
  left (x : α) : bwd (fwd x) = x
  right (x : α) : fwd (bwd x) = x

namespace Perm

variable {α : Type u}

theorem same {a b : Perm α} (h : ∀ x, a.fwd x = b.fwd x) : a = b := by
  have k : ∀ x, a.bwd x = b.bwd x := by
    intro x
    calc
      _ = b.bwd (b.fwd (a.bwd x)) := (b.left _).symm
      _ = b.bwd x := by rw [← h, a.right]
  have f := funext h
  have g := funext k
  cases a
  cases b
  simp only at f g
  cases f
  cases g
  rfl

def compose (p q : Perm α) : Perm α where
  fwd x := p.fwd (q.fwd x)
  bwd x := q.bwd (p.bwd x)
  left x := by rw [p.left, q.left]
  right x := by rw [q.right, p.right]

instance : GroupLaw (Perm α) where
  mul := compose
  inv p := ⟨p.bwd, p.fwd, p.right, p.left⟩
  unit := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul p := same p.left
  mul_inv p := same p.right

def swap01 : Fin 3 → Fin 3 := fun x => if x = 0 then 1 else if x = 1 then 0 else x
def swap12 : Fin 3 → Fin 3 := fun x => if x = 1 then 2 else if x = 2 then 1 else x

theorem twice01 : ∀ x, swap01 (swap01 x) = x := by decide
theorem twice12 : ∀ x, swap12 (swap12 x) = x := by decide

def a01 : Perm (Fin 3) := ⟨swap01, swap01, twice01, twice01⟩
def a12 : Perm (Fin 3) := ⟨swap12, swap12, twice12, twice12⟩

theorem noncommute : a01 ◇ a12 ≠ a12 ◇ a01 := by
  intro h
  have atZero := congrArg (fun p => p.fwd 0) h
  change (1 : Fin 3) = 2 at atZero
  exact (by decide : (1 : Fin 3) ≠ 2) atZero

theorem concrete (j : Jobs (Perm (Fin 3))) :
    run (run j (supplier a12)) (supplier a01) ≠
    run (run j (supplier a01)) (supplier a12) :=
  orderDetected _ _ j noncommute

end Perm
end Relative



namespace Relative

open GroupLaw
local infixl:70 " ◇ " => GroupLaw.mul
variable {G : Type u} [GroupLaw G]

/- Arbitrarily many reads of a live neighbor, interleaved with its own work.
   The log is mathematical evidence, never a register accessed by a gate.

   This relation deliberately includes a superset of the admissible temporal
   paths. There is no release of the *oldest* pair in the relation, since that
   event ends the lifetime of the relative instruction. The live neighbor need
   not know how many reads there are, nor which read will be the last.
-/

def extendLive (r : Exposed G) (y : G) : Exposed G :=
  let p := opening (r.leader, y)
  ⟨r.oldest, p.1 :: r.later, p.2⟩

def turnLive (r : Exposed G) (d : G) : Exposed G :=
  { r with leader := (contact (r.leader, d)).1 }

def shortenLive (old d : G) (ds : List G) (a : G) : Exposed G :=
  ⟨old, ds, (release (d, a)).1⟩

theorem extendPhysical (r : Exposed G) (y : G) :
    pack (extendLive r y) = enroll (pack r) y := by
  rfl

theorem turnPhysical (r : Exposed G) (d : G) :
    pack (turnLive r d) = act d (pack r) := by
  rfl

theorem shortenPhysical (old d : G) (ds : List G) (a : G) :
    unwind 1 (pack (⟨old, d :: ds, a⟩ : Exposed G)) =
      (pack (shortenLive old d ds a), [(release (d, a)).2]) := by
  rfl

inductive History (start : Exposed G) : Exposed G → List (Jobs G × Jobs G) → Prop
  | begin : History start start []
  | extend {r log} (y : G) :
      History start r log → History start (extendLive r y) log
  | turn {r log} (d : G) :
      History start r log → History start (turnLive r d) log
  | shorten {old d ds a log} :
      History start ⟨old, d :: ds, a⟩ log →
      History start (shortenLive old d ds a) log
  | read {r log} (j : Jobs G) :
      History start r log →
      History start (meet (encode j.1 j.2) r).2 ((j, run j r) :: log)

theorem historyCorrect {start r : Exposed G} {log : List (Jobs G × Jobs G)}
    (path : History start r log) :
    r.oldest = start.oldest ∧
      ∀ pair ∈ log, pair.2 = pay start.oldest pair.1.1 pair.1.2 := by
  induction path with
  | begin => exact ⟨rfl, by simp⟩
  | extend _ _ ih => exact ih
  | turn _ _ ih => exact ih
  | shorten _ ih => exact ih
  | read j _ ih =>
    refine ⟨ih.1, ?_⟩
    intro pair hp
    rcases List.mem_cons.mp hp with eq | rest
    · rw [eq]
      simp only [runAction, ih.1]
    · exact ih.2 pair rest

theorem liveHistory (h u v : G) (later : List G)
    {r : Exposed G} {log : List (Jobs G × Jobs G)}
    (path : History (live h u v later) r log) :
    r.oldest = rel u v ∧
      ∀ pair ∈ log, pair.2 = pay (rel u v) pair.1.1 pair.1.2 :=
  historyCorrect path

end Relative



namespace Relative

open GroupLaw
local infixl:70 " ◇ " => GroupLaw.mul
variable {G : Type u} [GroupLaw G]

/- Reversibility on the full basis, including frames outside a chosen test. -/

theorem allFrames (f : Frame G) :
    encode (finish f).1 (finish f).2 = f := by
  rcases f with ⟨ds, a⟩
  unfold finish
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [decode, release, encode, ih, enroll, opening, uniqueRel]

def times (g : G) (j : Jobs G) : Jobs G := pay g j.1 j.2

theorem twice (g h : G) (j : Jobs G) :
    times g (times h j) = times (g ◇ h) j := by
  simp only [times, pay, List.map_map, Function.comp_def, assoc]

theorem timesUnit (j : Jobs G) : times unit j = j := by
  simp [times, pay, one_mul]

/-- Logical basis of the incoming group, then the two original control
    participants of its neighbor and all remaining neighbor participants. -/
abbrev Both (G : Type u) := Jobs G × G × G × List G

def coupled (h : G) (p : Both G) : Both G :=
  let (j,u,v,ys) := p
  (times (rel u v) j, h ◇ u, h ◇ v, ys.map (fun y => h ◇ y))

def uncoupled (h : G) (p : Both G) : Both G :=
  let (j,u,v,ys) := p
  (times (inv (rel u v)) j, inv h ◇ u, inv h ◇ v, ys.map (fun y => inv h ◇ y))

def display (p : Both G) : Jobs G × Jobs G :=
  let (j,u,v,ys) := p
  (j, u, ys ++ [v])

theorem coupledPhysical (h : G) (p : Both G) :
    let (j,u,v,ys) := p
    let m := meet (encode j.1 j.2) (live h u v ys)
    (finish m.1, finish (pack m.2)) = display (coupled h p) := by
  rcases p with ⟨⟨x, xs⟩, u, v, ys⟩
  simpa only [display, coupled, times, pay, List.map_append, List.map_cons, List.map_nil]
    using twoGroups x h u v xs ys

theorem coupledPermutation (h : G) (p : Both G) :
    uncoupled h (coupled h p) = p ∧ coupled h (uncoupled h p) = p := by
  rcases p with ⟨j, u, v, ys⟩
  simp [coupled, uncoupled, invariant, twice, inv_mul, mul_inv, timesUnit,
    ← assoc, one_mul, Function.comp_def]

end Relative

#print axioms Relative.pairPermutation
#print axioms Relative.oneReturn
#print axioms Relative.allReturns
#print axioms Relative.allReversible
#print axioms Relative.changeOrigin
#print axioms Relative.exposedAfterReturns
#print axioms Relative.liveStable
#print axioms Relative.twoGroups
#print axioms Relative.stillAvailable
#print axioms Relative.growLater
#print axioms Relative.restoredFault
#print axioms Relative.distinguishable
#print axioms Relative.orderDetected
#print axioms Relative.Perm.concrete
#print axioms Relative.extendPhysical
#print axioms Relative.turnPhysical
#print axioms Relative.shortenPhysical
#print axioms Relative.liveHistory
#print axioms Relative.allFrames
#print axioms Relative.coupledPhysical
#print axioms Relative.coupledPermutation
