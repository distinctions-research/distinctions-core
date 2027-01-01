module

public import Std

@[expose] public section

/-!
# A reversible private repair with one additional label per ray

The arbitrary label type H only has to support the specified permutations
and the word-valued decoder. The second half builds an explicit family
on one idle label and three colors with an arbitrary index set.
-/
namespace Distinctions.Observer.WitnessRepair

abbrev Word := Bool × Bool
def zero : Word := (false, false)
def add (x y : Word) : Word := (x.1 ^^ y.1, x.2 ^^ y.2)
def S (x : Word) : Word := (x.2, x.1)

local infixl:65 " ⊞ " => add

@[simp] theorem S_zero : S zero = zero := rfl
@[simp] theorem S_twice (x : Word) : S (S x) = x := rfl
theorem S_add (x y : Word) : S (x ⊞ y) = S x ⊞ S y := rfl

@[simp] theorem zero_add (x : Word) : zero ⊞ x = x := by
  exact Prod.ext (Bool.false_xor _) (Bool.false_xor _)
@[simp] theorem add_zero (x : Word) : x ⊞ zero = x := by
  exact Prod.ext (Bool.xor_false _) (Bool.xor_false _)
theorem add_assoc (x y z : Word) : (x ⊞ y) ⊞ z = x ⊞ (y ⊞ z) := by
  exact Prod.ext (Bool.xor_assoc _ _ _) (Bool.xor_assoc _ _ _)
theorem add_comm (x y : Word) : x ⊞ y = y ⊞ x := by
  exact Prod.ext (Bool.xor_comm _ _) (Bool.xor_comm _ _)
@[simp] theorem add_self (x : Word) : x ⊞ x = zero := by
  exact Prod.ext (Bool.xor_self _) (Bool.xor_self _)
@[simp] theorem cancel (x y : Word) : x ⊞ (x ⊞ y) = y := by
  rw [← add_assoc, add_self, zero_add]
@[simp] theorem cancel_right (x y : Word) : (x ⊞ y) ⊞ x = y := by
  rw [add_comm (x ⊞ y), cancel]
@[simp] theorem cancel_inside (x y : Word) : x ⊞ (y ⊞ x) = y := by
  rw [add_comm y x, cancel]

theorem mask_cancel (x y : Word) : x ⊞ y ⊞ y = x := by
  rw [add_assoc, add_self, add_zero]

def issue (x y a : Word) := x ⊞ S (y ⊞ a)
def recover (x y p : Word) := y ⊞ S (x ⊞ p)

theorem recover_issue (x y a : Word) : recover x y (issue x y a) = a := by
  unfold recover issue
  rw [cancel, S_twice, cancel]

theorem issue_recover (x y p : Word) : issue x y (recover x y p) = p := by
  exact recover_issue y x p

theorem split_issue (x y a b : Word) :
    issue x y a ⊞ issue x y b = S (a ⊞ b) := by
  unfold issue
  rw [← add_assoc, cancel_right, ← S_add, ← add_assoc, cancel_right]

theorem split_recover (x y p q : Word) :
    recover x y p ⊞ recover x y q = S (p ⊞ q) :=
  split_issue y x p q

structure Perm (H : Type) where
  f : H → H
  g : H → H
  gf : ∀ h, g (f h) = h
  fg : ∀ h, f (g h) = h

structure Law (H : Type) where
  D : H → Word
  turn : Word → Word → Perm H

structure Visit (H : Type) where
  a : Word
  x : Word
  u : H
  b : Word
  y : Word
  h : H

section Gate
variable {H : Type} (L : Law H)

def err (t : Visit H) := t.a ⊞ t.b
def p (t : Visit H) := issue t.x t.y t.a
def q (t : Visit H) := issue t.x t.y t.b
def tag (t : Visit H) := (L.turn (err t) t.y).f t.h

def meet (t : Visit H) : Visit H :=
  ⟨t.y, q t ⊞ L.D (tag L t), tag L t, t.x, p t, t.u⟩

def undo (z : Visit H) : Visit H :=
  let neg := z.x ⊞ L.D z.u
  let e := S (z.y ⊞ neg)
  ⟨recover z.b z.a z.y, z.b, z.h,
   recover z.b z.a neg, z.a, (L.turn e z.a).g z.u⟩

theorem undo_meet (t : Visit H) : undo L (meet L t) = t := by
  let v := tag L t
  let a := t.a
  let b := t.b
  let x := t.x
  let y := t.y
  change (⟨recover x y (issue x y a), x, t.u,
    recover x y (issue x y b ⊞ L.D v ⊞ L.D v), y,
    (L.turn (S (issue x y a ⊞ (issue x y b ⊞ L.D v ⊞ L.D v))) y).g v⟩ : Visit H) = t
  rw [mask_cancel, split_issue, S_twice, recover_issue, recover_issue]
  rw [show (L.turn (a ⊞ b) y).g v = t.h from (L.turn (a ⊞ b) y).gf t.h]

theorem meet_undo (z : Visit H) : meet L (undo L z) = z := by
  let x := z.b
  let y := z.a
  let r := z.y
  let s := z.x ⊞ L.D z.u
  let h := (L.turn (S (r ⊞ s)) y).g z.u
  let e := recover x y r ⊞ recover x y s
  have aux : (L.turn e y).f h = z.u := by
    unfold e
    rw [split_recover]
    exact (L.turn (S (r ⊞ s)) y).fg z.u
  change (⟨y, issue x y (recover x y s) ⊞ L.D ((L.turn e y).f h),
    (L.turn e y).f h, x, issue x y (recover x y r), z.h⟩ : Visit H) = z
  rw [aux, issue_recover, issue_recover]
  unfold s
  rw [mask_cancel]

/-- The two neighboring visits that follow t send their inside rays
to the reunion. Only the first records and returning negative label
are read there. All other records at those visits can be arbitrary. -/
def reunion (t left right : Visit H) : Visit H :=
  let z := meet L t
  let l := meet L { left with b := z.b, y := z.y, h := z.h }
  let r := meet L { right with a := z.a, x := z.x, u := z.u }
  ⟨l.a,l.x,l.u,r.b,r.y,r.h⟩

theorem due (t l r : Visit H) :
    (reunion L t l r).a = p t ∧
    (reunion L t l r).b = q t ⊞ L.D (tag L t) ∧
    (reunion L t l r).h = tag L t :=
  ⟨rfl,rfl,rfl⟩

theorem corrected (t l r : Visit H) :
    (reunion L t l r).a = p t ∧
    (reunion L t l r).b ⊞ L.D (reunion L t l r).h = q t :=
  ⟨rfl,mask_cancel (q t) (L.D (tag L t))⟩

def nextPair (e y : Word) (h : H) : Word × H :=
  let v := (L.turn e y).f h
  (S e ⊞ L.D v,v)

theorem return_law (t l r : Visit H) :
    (err (reunion L t l r), (reunion L t l r).h) =
    nextPair L (err t) t.y t.h := by
  change (issue t.x t.y t.a ⊞ (issue t.x t.y t.b ⊞ L.D (tag L t)),tag L t) =
    (S (t.a ⊞ t.b) ⊞ L.D (tag L t),tag L t)
  rw [← add_assoc, split_issue]

theorem no_mask (d : ∀ h, L.D h = zero) (t l r : Visit H) :
    err (reunion L t l r) = S (err t) := by
  have e := congrArg Prod.fst (return_law L t l r)
  change err (reunion L t l r) = S (err t) ⊞ L.D (tag L t) at e
  rw [d, add_zero] at e
  exact e

theorem singleton_obstruction (L₀ : Law Unit) (d : L₀.D () = zero)
    (t l r : Visit Unit) (bad : err t ≠ zero) :
    err (reunion L₀ t l r) ≠ zero := by
  intro eq
  rw [no_mask L₀ (fun _ => d)] at eq
  exact bad (congrArg S eq)

/-- A triangular grid indexed by the left origin i and depth n+1.
The base may be any first layer of Visit states. -/
def grid (B : Nat → Visit H) (i : Nat) : Nat → Visit H
  | 0 => B i
  | n+1 =>
    let l := meet L (grid B i n)
    let r := meet L (grid B (i+1) n)
    ⟨l.a,l.x,l.u,r.b,r.y,r.h⟩

theorem grid_reunion (B : Nat → Visit H) (i n : Nat) :
    grid L B i (n+2) =
    reunion L (grid L B (i+1) n)
      (meet L (grid L B i n)) (meet L (grid L B (i+2) n)) := rfl

theorem grid_law (B : Nat → Visit H) (i n : Nat) :
    let t := grid L B (i+1) n
    let z := grid L B i (n+2)
    (err z,z.h) = nextPair L (err t) t.y t.h :=
  return_law L (grid L B (i+1) n)
    (meet L (grid L B i n)) (meet L (grid L B (i+2) n))

theorem grid_private (B : Nat → Visit H) (i n : Nat) :
    let t := grid L B (i+1) n
    let z := grid L B i (n+2)
    z.a = p t ∧ z.b ⊞ L.D z.h = q t :=
  corrected L (grid L B (i+1) n)
    (meet L (grid L B i n)) (meet L (grid L B (i+2) n))

end Gate

section Jobs
variable {H A : Type} (L : Law H) (F : Word → Perm A)

/-- The job alphabet is arbitrary. A frame is an invertible operation on it.
The gate never selects a branch by inspecting a job. -/
structure Jobs (A : Type) where
  up : A
  vp : A
  um : A
  vm : A

def exchange (j : Jobs A) : Jobs A := ⟨j.vm,j.um,j.vp,j.up⟩

/-- Required frames of the due and pending jobs on each carrier. -/
def frames (t : Visit H) (j : Jobs A) : Jobs A :=
  ⟨(F t.a).f j.up, (F (t.x ⊞ L.D t.u)).f j.vp,
   (F (t.b ⊞ L.D t.h)).f j.um, (F t.y).f j.vm⟩

/-- Only the due loads are decoded, each from its own carrier. -/
def readDue (t : Visit H) (j : Jobs A) : A × A :=
  ((F t.a).g j.up, (F (t.b ⊞ L.D t.h)).g j.um)

theorem private_restoration (t : Visit H) (j : Jobs A) :
    readDue L F t (frames L F t j) = (j.up,j.um) :=
  Prod.ext ((F t.a).gf j.up) ((F (t.b ⊞ L.D t.h)).gf j.um)

/-- Each restored source takes its own command. Both pending loads cross
unchanged into the opposite due lanes. -/
def serve (t : Visit H) (j : Jobs A) : Jobs A :=
  let r := readDue L F t j
  ⟨j.vm, (F (q t)).f r.2, j.vp, (F (p t)).f r.1⟩

theorem work_preserved (t : Visit H) (j : Jobs A) :
    serve L F t (frames L F t j) =
      frames L F (meet L t) (exchange j) := by
  unfold serve
  rw [private_restoration]
  change (⟨(F t.y).f j.vm,(F (q t)).f j.um,
          (F (t.x ⊞ L.D t.u)).f j.vp,(F (p t)).f j.up⟩ : Jobs A) =
      ⟨(F t.y).f j.vm,(F (q t ⊞ L.D (tag L t) ⊞ L.D (tag L t))).f j.um,
       (F (t.x ⊞ L.D t.u)).f j.vp,(F (p t)).f j.up⟩
  rw [mask_cancel]

def unServe (t : Visit H) (j : Jobs A) : Jobs A :=
  ⟨(F t.a).f ((F (p t)).g j.vm),j.um,
   (F (t.b ⊞ L.D t.h)).f ((F (q t)).g j.vp),j.up⟩

theorem reverse_work (t : Visit H) (j : Jobs A) :
    unServe L F t (serve L F t j) = j := by
  let a := t.a
  let b := t.b ⊞ L.D t.h
  change (⟨(F a).f ((F (p t)).g ((F (p t)).f ((F a).g j.up))),j.vp,
           (F b).f ((F (q t)).g ((F (q t)).f ((F b).g j.um))),j.vm⟩ : Jobs A) = j
  rw [(F (p t)).gf, (F a).fg, (F (q t)).gf, (F b).fg]

theorem forward_work (t : Visit H) (j : Jobs A) :
    serve L F t (unServe L F t j) = j := by
  let a := t.a
  let b := t.b ⊞ L.D t.h
  change (⟨j.up,(F (q t)).f ((F b).g ((F b).f ((F (q t)).g j.vp))),
           j.um,(F (p t)).f ((F a).g ((F a).f ((F (p t)).g j.vm)))⟩ : Jobs A) = j
  rw [(F b).gf, (F (q t)).fg, (F a).gf, (F (p t)).fg]

end Jobs

/-! For a fixed control y, even the local pair of discrepancy and label
has its own explicit inverse. No independence assumption about y is used. -/
section Pair
variable {H : Type} (L : Law H)
def previousPair (v y : Word) (t : H) : Word × H :=
  let e := S (v ⊞ L.D t)
  (e,(L.turn e y).g t)

theorem previous_next (e y : Word) (h : H) :
    previousPair L (nextPair L e y h).1 y (nextPair L e y h).2 = (e,h) := by
  let v := (L.turn e y).f h
  change (S (S e ⊞ L.D v ⊞ L.D v), (L.turn (S (S e ⊞ L.D v ⊞ L.D v)) y).g v) = _
  rw [mask_cancel, S_twice]
  exact Prod.ext rfl ((L.turn e y).gf h)

theorem next_previous (v y : Word) (t : H) :
    nextPair L (previousPair L v y t).1 y (previousPair L v y t).2 = (v,t) := by
  let e := S (v ⊞ L.D t)
  change (S (S (v ⊞ L.D t)) ⊞ L.D ((L.turn e y).f ((L.turn e y).g t)),
          (L.turn e y).f ((L.turn e y).g t)) = _
  rw [(L.turn e y).fg, S_twice, mask_cancel]

end Pair

def invol {I : Type} (f : I → I) (h : ∀ i, f (f i) = i) : Perm I :=
  ⟨f, f, h, h⟩

def after {I : Type} (P Q : Perm I) : Perm I where
  f i := P.f (Q.f i)
  g i := Q.g (P.g i)
  gf i := by rw [P.gf, Q.gf]
  fg i := by rw [Q.fg, P.fg]

/-- All three nonzero words. -/
inductive Color where
  | left | right | both
deriving DecidableEq

def val : Color → Word
  | .left => (true,false)
  | .right => (false,true)
  | .both => (true,true)

def flip : Color → Color
  | .left => .right
  | .right => .left
  | .both => .both

theorem flip_flip (r : Color) : flip (flip r) = r := by cases r <;> rfl
theorem reflect (r : Color) : S (val r) = val (flip r) := by cases r <;> rfl
theorem nonzero (r : Color) : val r ≠ zero := by
  cases r <;> intro h <;> cases h

def color : Word → Option Color
  | (false,false) => none
  | (true,false) => some .left
  | (false,true) => some .right
  | (true,true) => some .both

theorem color_val (r : Color) : color (val r) = some r := by cases r <;> rfl

inductive Label (I : Type) where
  | idle
  | active (r : Color) (i : I)

open Label

section Mechanism
variable {I : Type} [DecidableEq I] (o : I) (move : Word → Perm I)

/-- The only nonzero readouts occur at the distinguished index o. -/
def mask : Label I → Word
  | idle => zero
  | active r i => if i = o then S (val r) else zero

def liftIndex (P : Perm I) : Perm (Label I) where
  f h := match h with
    | idle => idle
    | active r i => active r (P.f i)
  g h := match h with
    | idle => idle
    | active r i => active r (P.g i)
  gf h := by
    cases h with
    | idle => rfl
    | active r i => exact congrArg (active r) (P.gf i)
  fg h := by
    cases h with
    | idle => rfl
    | active r i => exact congrArg (active r) (P.fg i)

/-- Two involutions supply the previously unspecified sectors of a
nonzero discrepancy branch. -/
def adjust : Color → Color → Color
  | .both, s => s
  | .left, s => flip s
  | .right, s => flip s

theorem adjust_twice (r s : Color) : adjust r (adjust r s) = s := by
  cases r <;> cases s <;> rfl

theorem adjust_back (r : Color) : adjust (flip r) r = flip r := by
  cases r <;> rfl

def reflectEntry (t : Color) : Label I → Label I
  | idle => idle
  | active r i => if i = o then active (adjust t r) i else active r i

theorem reflectEntry_twice (t : Color) (h : Label I) :
    reflectEntry o t (reflectEntry o t h) = h := by
  cases h with
  | idle => rfl
  | active r i =>
    by_cases z : i = o
    · rw [reflectEntry, if_pos z, reflectEntry, if_pos z, adjust_twice]
    · rw [reflectEntry, if_neg z, reflectEntry, if_neg z]

def exchangeIdle (r : Color) : Label I → Label I
  | idle => active r o
  | active s i => if s = r ∧ i = o then idle else active s i

theorem exchangeIdle_twice (r : Color) (h : Label I) :
    exchangeIdle o r (exchangeIdle o r h) = h := by
  cases h with
  | idle => rw [exchangeIdle, exchangeIdle, if_pos (And.intro rfl rfl)]
  | active s i =>
    by_cases z : s = r ∧ i = o
    · rcases z with ⟨rfl,rfl⟩
      rw [exchangeIdle, if_pos (And.intro rfl rfl), exchangeIdle]
    · rw [exchangeIdle, if_neg z, exchangeIdle, if_neg z]

def branch (r : Color) : Perm (Label I) :=
  after (invol (exchangeIdle o r) (exchangeIdle_twice o r))
        (invol (reflectEntry o r) (reflectEntry_twice o r))

def dictionary : Law (Label I) where
  D := mask o
  turn e y := match color e with
    | none => liftIndex (move y)
    | some r => branch o r

theorem nonzero_branch (r : Color) (y : Word) :
    (dictionary o move).turn (val r) y = branch o r := by
  change (match color (val r) with
    | none => liftIndex (move y)
    | some t => branch o t) = _
  rw [color_val]

theorem suppress (r : Color) (y : Word) :
    nextPair (dictionary o move) (val r) y idle =
    (zero,active r o) := by
  unfold nextPair
  rw [nonzero_branch]
  change (S (val r) ⊞ mask o (active r o),active r o) = _
  rw [mask, if_pos rfl, add_self]

theorem advance (r : Color) (i : I) (y : Word) :
    nextPair (dictionary o move) zero y (active r i) =
    ((if (move y).f i = o then S (val r) else zero),active r ((move y).f i)) := by
  change (zero ⊞ mask o (active r ((move y).f i)),active r ((move y).f i)) = _
  rw [zero_add, mask]

theorem away (r : Color) (i : I) (y : Word) (z : (move y).f i ≠ o) :
    nextPair (dictionary o move) zero y (active r i) =
    (zero,active r ((move y).f i)) := by
  rw [advance, if_neg z]

theorem lands (r : Color) (i : I) (y : Word) (z : (move y).f i = o) :
    nextPair (dictionary o move) zero y (active r i) =
    (S (val r),active r o) := by
  rw [advance, if_pos z, z]

theorem release (r : Color) (y : Word) :
    nextPair (dictionary o move) (S (val r)) y (active r o) =
    (val r,idle) := by
  have h : ((dictionary o move).turn (S (val r)) y).f (active r o) = idle := by
    rw [reflect, nonzero_branch]
    change exchangeIdle o (flip r) (reflectEntry o (flip r) (active r o)) = idle
    rw [reflectEntry, if_pos rfl, adjust_back, exchangeIdle, if_pos (And.intro rfl rfl)]
  unfold nextPair
  rw [h]
  exact Prod.ext (add_zero (val r)) rfl

end Mechanism

/-! For a fixed color, the discrepancy and label have a closed
set of |I|+2 states. Each choice of y permutes that set. A variable,
state-dependent choice of y is not assumed to preserve its uniform law. -/
inductive Stage (I : Type) where
  | start
  | passing (i : I)
  | finish

open Stage

section Active
variable {I : Type} (o : I) (move : Word → Perm I)

def present (r : Color) : Stage I → Word × Label I
  | start => (val r,idle)
  | passing i => (zero,active r i)
  | finish => (S (val r),active r o)

def identify : Word × Label I → Stage I
  | (_,idle) => start
  | (e,active _ i) => if e = zero then passing i else finish

theorem stage_read (r : Color) (s : Stage I) :
    identify (present o r s) = s := by
  cases s with
  | start => rfl
  | passing i => rw [present, identify, if_pos rfl]
  | finish => rw [present, identify, reflect, if_neg (nonzero (flip r))]

theorem stage_injective (r : Color) (s t : Stage I)
    (eq : present o r s = present o r t) : s = t := by
  have h := congrArg identify eq
  rw [stage_read, stage_read] at h
  exact h

variable [DecidableEq I]

def step (y : Word) : Stage I → Stage I
  | start => passing o
  | passing i =>
      if (move y).f i = o then finish else passing ((move y).f i)
  | finish => start

def rewind (y : Word) : Stage I → Stage I
  | start => finish
  | passing i => if i = o then start else passing ((move y).g i)
  | finish => passing ((move y).g o)

theorem rewind_step (y : Word) (s : Stage I) :
    rewind o move y (step o move y s) = s := by
  cases s with
  | start => rw [step, rewind, if_pos rfl]
  | finish => rfl
  | passing i =>
    by_cases h : (move y).f i = o
    · rw [step, if_pos h, rewind, ← h, (move y).gf]
    · rw [step, if_neg h, rewind, if_neg h, (move y).gf]

theorem step_rewind (y : Word) (s : Stage I) :
    step o move y (rewind o move y s) = s := by
  cases s with
  | start => rfl
  | finish => rw [rewind, step, (move y).fg, if_pos rfl]
  | passing i =>
    by_cases h : i = o
    · rw [rewind, if_pos h, step, h]
    · rw [rewind, if_neg h, step, (move y).fg, if_neg h]

theorem stage_transport (r : Color) (s : Stage I) (y : Word) :
    nextPair (dictionary o move) (present o r s).1 y (present o r s).2 =
    present o r (step o move y s) := by
  cases s with
  | start => exact suppress o move r y
  | finish => exact release o move r y
  | passing i =>
    change nextPair (dictionary o move) zero y (active r i) = _
    by_cases h : (move y).f i = o
    · rw [lands o move r i y h, step, if_pos h, present]
    · rw [away o move r i y h, step, if_neg h, present]

end Active

/-! An explicit finite instance with k=n+1 indices. The first bit
of the actual pending word selects either one or two cyclic advances. -/
section Finite

def up (n : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  if l : i.val < n then ⟨i.val+1,Nat.succ_lt_succ l⟩ else ⟨0,Nat.zero_lt_succ n⟩

def down (n : Nat) : Fin (n+1) → Fin (n+1)
  | ⟨0,_⟩ => ⟨n,Nat.lt_succ_self n⟩
  | ⟨i+1,l⟩ => ⟨i,Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ l)⟩

theorem down_up (n : Nat) (i : Fin (n+1)) : down n (up n i) = i := by
  by_cases l : i.val < n
  · rw [up, dif_pos l]
    rfl
  · rw [up, dif_neg l]
    exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt l) (Nat.le_of_lt_succ i.isLt))

theorem up_down (n : Nat) (i : Fin (n+1)) : up n (down n i) = i := by
  rcases i with ⟨k,l⟩
  cases k with
  | zero =>
    rw [down, up, dif_neg (Nat.lt_irrefl n)]
  | succ k =>
    rw [down, up, dif_pos (Nat.lt_of_succ_lt_succ l)]

def cycle (n : Nat) : Perm (Fin (n+1)) :=
  ⟨up n,down n,down_up n,up_down n⟩

def driven (n : Nat) (y : Word) : Perm (Fin (n+1)) :=
  if y.1 then after (cycle n) (cycle n) else cycle n

def origin (n : Nat) : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩

def device (n : Nat) := dictionary (origin n) (driven n)

theorem finite_reversible (n : Nat) (t : Visit (Label (Fin (n+1)))) :
    undo (device n) (meet (device n) t) = t ∧
    meet (device n) (undo (device n) t) = t :=
  ⟨undo_meet (device n) t, meet_undo (device n) t⟩

theorem finite_advance (n : Nat) (r : Color) (i : Fin (n+1)) (y : Word) :
    let j := if y.1 then up n (up n i) else up n i
    nextPair (device n) zero y (active r i) =
      ((if j = origin n then S (val r) else zero),active r j) := by
  rcases y with ⟨v,w⟩
  cases v with
  | false => exact advance (origin n) (driven n) r i (false,w)
  | true => exact advance (origin n) (driven n) r i (true,w)

/-- At an idle site every discrepancy, including zero, gives agreement
at the next reunion. Idle input is a resource at this step. -/
theorem finite_idle (n : Nat) (e y : Word) :
    (nextPair (device n) e y idle).1 = zero := by
  rcases e with ⟨s,t⟩
  cases s <;> cases t
  · rfl
  · exact congrArg Prod.fst (suppress (origin n) (driven n) .right y)
  · exact congrArg Prod.fst (suppress (origin n) (driven n) .left y)
  · exact congrArg Prod.fst (suppress (origin n) (driven n) .both y)

theorem grid_idle (n : Nat) (B : Nat → Visit (Label (Fin (n+1)))) (i k : Nat)
    (idle_tag : (grid (device n) B (i+1) k).h = idle) :
    err (grid (device n) B i (k+2)) = zero := by
  let t := grid (device n) B (i+1) k
  have eq := congrArg Prod.fst (grid_law (device n) B i k)
  change err (grid (device n) B i (k+2)) =
    (nextPair (device n) (err t) t.y t.h).1 at eq
  change t.h = idle at idle_tag
  rw [idle_tag, finite_idle] at eq
  exact eq

end Finite

end Distinctions.Observer.WitnessRepair

