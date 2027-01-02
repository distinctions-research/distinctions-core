module

public import Spacetime.Symmetry

@[expose] public section

namespace Next
open Closure.Anonymous
variable {C : Type} [DecidableEq C]
def on3 (a b c : C) := scatter (a,b,c) ≠ (a,b,c)
def lone (c x y : C) := (x ≠ c ∧ y = c) ∨ (x = c ∧ y ≠ c)
def privateName (c x y : C) := if x = c then y else x
def one (c a b d e : C) :=
  on3 c a b ∧ on3 c d e ∧
  ¬on3 (scatter (c,a,b)).1 d e ∧ ¬on3 (scatter (c,d,e)).1 a b
def two (a b c d : C) :=
  on3 a b c ∧ on3 a b d ∧
  ¬on3 (scatter (a,b,c)).1 (scatter (a,b,c)).2.1 d ∧
  ¬on3 (scatter (a,b,d)).1 (scatter (a,b,d)).2.1 c
set_option maxHeartbeats 2000000
theorem overlap_one (c a b d e : C) :
    one c a b d e ↔
    (a = b ∧ b = d ∧ d = e ∧ c ≠ a) ∨
    (lone c a b ∧ lone c d e ∧ privateName c a b ≠ privateName c d e) := by
  simp only [one,on3,lone,privateName,scatter]
  grind
theorem overlap_two (a b c d : C) :
    two a b c d ↔ (a = b ∧ c = d ∧ a ≠ c) := by
  simp only [two,on3,scatter]
  grind
theorem binary_one (c a b d e : Bool) :
    one c a b d e ↔ a = b ∧ b = d ∧ d = e ∧ c ≠ a := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> simp [one, on3, scatter]
def carry (b a : C) : C × C × C × C :=
  let old := scatter (b,a,a)
  (old.1,scatter (old.2.1,old.2.2,a))
theorem clean (a b : C) : carry b a = (a,a,a,b) := by
  simp only [carry,scatter]
  grind
#print axioms overlap_one
#print axioms overlap_two
#print axioms binary_one
#print axioms clean
end Next
