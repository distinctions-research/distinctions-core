module

public import Std

@[expose] public section

/-! A legal twelve-step loop on the double star. Further results check the
    coefficient elimination and dimension divisibility, not the full physics. -/
namespace ReturnHome21.Loop
open Lean.Grind
set_option maxHeartbeats 1000000

def plus (i : Nat) : Bool := i == 0 || i == 1 || i == 4
def launch : List Nat := [0,1,2,3,4,5]
def edge (i : Nat) : Nat × Nat :=
  match i with
  | 0 => (2,0)
  | 1 => (2,1)
  | 2 => (2,3)
  | 3 => (3,4)
  | _ => (3,5)

def run (w : List Nat) (p q : Int) :
    List Nat → Option (List Nat × Int × Int)
  | [] => some (w,p,q)
  | i::is =>
    let (x,y) := edge i
    let a := w[x]?.getD 6
    let b := w[y]?.getD 6
    let s : Int := if plus a then 1 else -1
    if i > 4 || a == 6 || b == 6 || plus a == plus b then none
    else run ((w.set x b).set y a)
      (if i == 1 && plus (w[0]?.getD 6) then p+s else p)
      (if i == 4 && plus (w[4]?.getD 6) then q+s else q) is

def endSlots : List Nat := [1,4,2,3,0,5]
theorem legalCycle :
    run launch 0 0 [1,2,4,3,2,1,0,2,3,4,2,0] = some (endSlots, 0, 0) := by
  decide
theorem sameSigns : endSlots.map plus = launch.map plus := by decide
theorem workShift : endSlots.filter plus = [1,4,0] ∧ launch.filter plus = [0,1,4] := by
  decide

section Algebra
variable {K : Type} [CommRing K]

-- The t^12 amplitude table and the 2-by-10 cross term produce the
-- coefficient vector used by the elimination.
theorem combination (a b c d e : K) :
    2*(123*a+123*b+73*c+129*d+75*e)+2*66*18*(a+b+d)
    = 2622*a+2622*b+146*c+2634*d+150*e := by
  grind

theorem elimination (q b a c m10 m12 : K)
    (tenth : m10 = -(36*b*a)) (twelfth : m12 = b*(q*a+2*c)) :
    36*m12+q*m10 = 72*b*c := by
  grind

theorem fail (q b a c m10 m12 : K)
    (tenth : m10 = -(36*b*a)) (twelfth : m12 = b*(q*a+2*c))
    (nz : 72*b*c ≠ 0) :
    ¬ (m10 = 0 ∧ m12 = 0) := by
  have e := elimination q b a c m10 m12 tenth twelfth
  rintro ⟨u,v⟩
  apply nz
  rw [← e, u, v]
  grind
end Algebra

theorem dimension (d x y : Nat) (h : d = 18*x) (k : d = 4*y) :
    d = 36*(x/2) := by
  omega

#print axioms legalCycle
#print axioms sameSigns
#print axioms workShift
#print axioms combination
#print axioms elimination
#print axioms fail
#print axioms dimension
end ReturnHome21.Loop
