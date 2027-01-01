module

public import Std

@[expose] public section

/-!
# A contact which can renew its own readers

Two members act as readers, a third as the target. Every position has
the same type. The target's two coordinates encode one protected bit.
A fresh cell is false, a spent cell true. The complete local operation
is an involution. Both orientations use the same cell distribution.

If the readers agree, exchange the target's disagreement with the
incoming cell. Otherwise a spent cell toggles the target. The second
branch is its own reverse and spends no cell. The gate is specified,
not deduced from a general memory requirement.
-/
namespace Collision

structure Member where
  report : Bool
  mask : Bool
  deriving DecidableEq, Repr

def payload (z : Member) := z.report ^^ z.mask
def write (z : Member) (bit : Bool) : Member :=
  ⟨bit, payload z ^^ bit⟩
def reflect (z : Member) : Member := ⟨!z.report,!z.mask⟩

def contact (a b : Bool) (z : Member) (u : Bool) : Member × Bool :=
  if a == b then (write z (a ^^ u), z.report ^^ a)
  else (write z (z.report ^^ u), u)

def burn (u v : Bool) : Int := (v.toNat : Int) - u.toNat
def flow (a b : Bool) (z : Member) (u : Bool) :=
  burn u (contact a b z u).2
def heading (a : Bool) : Int := if a then 1 else -1
def signed (a b : Bool) (z : Member) (u : Bool) := heading a * flow a b z u

theorem inverse (a b : Bool) (z : Member) (u : Bool) :
    contact a b (contact a b z u).1 (contact a b z u).2 = (z,u) := by
  rcases z with ⟨s,m⟩
  decide +revert

theorem conserved (a b : Bool) (z : Member) (u : Bool) :
    payload (contact a b z u).1 = payload z := by
  rcases z with ⟨s,m⟩
  decide +revert

theorem symmetries (a b : Bool) (z : Member) (u : Bool) :
    contact b a z u = contact a b z u ∧
    contact (!a) (!b) (reflect z) u = (reflect (contact a b z u).1,(contact a b z u).2) ∧
    signed (!a) (!b) (reflect z) u = -signed a b z u := by
  rcases z with ⟨s,m⟩
  decide +revert

theorem reverse_scores (a b : Bool) (z : Member) (u : Bool) :
    flow a b (contact a b z u).1 (contact a b z u).2 = -flow a b z u ∧
    signed a b (contact a b z u).1 (contact a b z u).2 = -signed a b z u := by
  rcases z with ⟨s,m⟩
  decide +revert

/-- The burn is observable from the reports at a labeled encounter.
An observer need not measure the auxiliary cell. -/
def read (a b s t : Bool) : Int :=
  if a == b then ((s ^^ a).toNat : Int) - (t ^^ a).toNat else 0

theorem visible (a b : Bool) (z : Member) (u : Bool) :
    read a b z.report (contact a b z u).1.report = flow a b z u := by
  rcases z with ⟨s,m⟩
  decide +revert

/-- A repaired target is itself sufficient, with one prior reader,
to restore an arbitrary next report. Removing the first repair changes
that second outcome if the next target initially disagrees. -/
theorem second_use (a : Bool) (z w : Member) (hz : z.report ≠ a) (hw : w.report ≠ a) :
    let r := (contact a a z false).1
    r.report = a ∧ r.mask ≠ z.mask ∧
    (contact r.report a w false).1.report = a ∧
    (contact z.report a w false).1.report ≠ a := by
  rcases z with ⟨s,m⟩
  rcases w with ⟨t,n⟩
  decide +revert

variable {I : Type} [DecidableEq I]
structure Offer (I : Type) where
  left : I
  right : I
  target : I
  distinct : left ≠ right
  first : left ≠ target
  second : right ≠ target

def applyAt (p : I → Member) (r : Offer I) (u : Bool) :=
  let step := contact (p r.left).report (p r.right).report (p r.target) u
  (fun i => if i = r.target then step.1 else p i, step.2)

theorem invert_at (p : I → Member) (r : Offer I) (u : Bool) :
    applyAt (applyAt p r u).1 r (applyAt p r u).2 = (p,u) := by
  simp only [applyAt,r.first,r.second,ite_false,ite_true,inverse]
  apply Prod.ext
  · funext i
    by_cases e : i = r.target <;> simp [e]
  · rfl

theorem all_payloads (p : I → Member) (r : Offer I) (u : Bool) (i : I) :
    payload ((applyAt p r u).1 i) = payload (p i) := by
  by_cases e : i = r.target <;> simp [applyAt,e,conserved]

/-- The reservoir may feed its outputs back in any order. Every cell
sent back as fresh appears with negative sign in this accounting. -/
def stock : List Bool → Int
  | [] => 0
  | u :: us => (u.toNat : Int) + stock us

def tape (p : I → Member) : List (Offer I × Bool) → (I → Member) × List (Offer I × Bool)
  | [] => (p,[])
  | (r,u) :: xs =>
    let s := applyAt p r u
    let tail := tape s.1 xs
    (tail.1,tail.2 ++ [(r,s.2)])

theorem unwind (p : I → Member) (xs : List (Offer I × Bool)) (r : Offer I) (u : Bool) :
    tape p (xs ++ [(r,u)]) =
      let s := tape p xs
      let endStep := applyAt s.1 r u
      (endStep.1,(r,endStep.2)::s.2) := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨s,v⟩
    simp only [List.cons_append,tape,ih]

theorem reverse_run (p : I → Member) (xs : List (Offer I × Bool)) :
    tape (tape p xs).1 (tape p xs).2 = (p,xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨r,u⟩
    simp only [tape,unwind,ih,invert_at]

def ones (xs : List (Offer I × Bool)) := stock (xs.map Prod.snd)
def spent (p : I → Member) : List (Offer I × Bool) → Int
  | [] => 0
  | (r,u) :: xs => burn u (applyAt p r u).2 + spent (applyAt p r u).1 xs

theorem append_stock (xs : List Bool) (u : Bool) :
    stock (xs ++ [u]) = stock xs + u.toNat := by
  induction xs with
  | nil => simp [stock]
  | cons a xs ih => rw [List.cons_append,stock,ih,stock]; omega

theorem accounting (p : I → Member) (xs : List (Offer I × Bool)) :
    spent p xs = ones (tape p xs).2 - ones xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨r,u⟩
    rw [spent,ih]
    simp only [ones,tape,List.map_append,List.map_cons,List.map_nil,append_stock,stock,burn]
    omega

theorem recycle (p : I → Member) (xs : List (Offer I × Bool))
    (restored : ones (tape p xs).2 = ones xs) : spent p xs = 0 := by
  rw [accounting,restored,Int.sub_self]

end Collision
