module

public import Std

@[expose] public section

/-!
The four-spin zero code uses three coefficients on complementary pairs
01/23, 02/13 and 03/12, with sum zero. The integral lattice spans the
complex code. The lemmas concern only finite relabelling and addition,
not the Hilbert-space or half-line arguments.
-/

namespace ReturnHomeXXIV.Fan

inductive Arm where
  | a | b | c
  deriving DecidableEq

structure Job where
  u : Int
  v : Int
  w : Int
  deriving DecidableEq

def zeroSum (t : Job) : Prop := t.u + t.v + t.w = 0

def trans (i : Arm) (t : Job) : Job :=
  match i with
  | .a => ⟨t.u, t.w, t.v⟩
  | .b => ⟨t.w, t.v, t.u⟩
  | .c => ⟨t.v, t.u, t.w⟩

def addJob (t s : Job) : Job := ⟨t.u+s.u, t.v+s.v, t.w+s.w⟩
def negJob (t : Job) : Job := ⟨-t.u, -t.v, -t.w⟩

theorem singleton (i : Arm) (t : Job) : trans i (trans i t) = t := by
  cases i <;> rfl

theorem twoArms (i j k : Arm) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (t : Job) (h : zeroSum t) :
    trans i (addJob (trans j t) (trans k t)) = negJob t := by
  unfold zeroSum at h
  cases i <;> cases j <;> cases k <;>
    simp_all [trans, addJob, negJob] <;> omega

def loopJob (t : Job) : Job :=
  trans .a (trans .c (trans .b (trans .a t)))

theorem loop_order_three (t : Job) : loopJob (loopJob (loopJob t)) = t := by
  rfl

theorem loop_nontrivial (t : Job) (h : zeroSum t) (e : loopJob t = t) :
    t = ⟨0, 0, 0⟩ := by
  cases t
  simp [loopJob, trans] at e
  simp [zeroSum] at h
  simp
  omega

/- none is the minority at slot 0. The other values are arm minorities. -/
def relocate (i : Arm) : Option Arm → Option Arm
  | none => some i
  | some j => if i = j then none else some j

theorem boot (j : Arm) :
    relocate j (relocate j none) = none := by
  simp [relocate]

theorem revisit (i j : Arm) (h : i ≠ j) :
    relocate j (some i) = some i ∧
    relocate i (relocate j (some i)) = none := by
  simp [relocate, Ne.symm h]

#print axioms singleton
#print axioms twoArms
#print axioms loop_order_three
#print axioms loop_nontrivial
#print axioms boot
#print axioms revisit
end ReturnHomeXXIV.Fan
