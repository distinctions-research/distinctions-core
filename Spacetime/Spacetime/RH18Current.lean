module

public import Std

@[expose] public section

namespace ReturnHome18.Current
open Lean.Grind
/- A crossing uses F(j,m)=(j XOR m,j). Deposited marks from consecutive
   crossings contribute in order. Last incoming mark flips the final result. -/
def F (j m : Bool) := (j ^^ m,j)
def G (j m : Bool) := (m,m ^^ j)
theorem inverse (j m : Bool) : G (F j m).1 (F j m).2 = (j,m) := by
  cases j <;> cases m <;> decide
theorem cycle (j m : Bool) : F (F j m).1 (F j m).2 = G j m := by
  cases j <;> cases m <;> decide
theorem one (a b m : Bool) : (F b (F a m).2).1 = (a ^^ b) := by
  cases a <;> cases b <;> cases m <;> decide

def flow (a b : Bool) : List Bool → Bool × Bool
  | [] => (a,b)
  | m::ms => flow (F a m).1 (F b (F a m).2).1 ms

theorem append (a b : Bool) (ms ns : List Bool) :
    flow a b (ms++ns)=flow (flow a b ms).1 (flow a b ms).2 ns := by
  induction ms generalizing a b with
  | nil => rfl
  | cons x tail ih => simp only [List.cons_append,flow]; apply ih

theorem last_flip (a b m n : Bool) :
    (flow a b [!m,n]).2 = !(flow a b [m,n]).2 := by
  cases a <;> cases b <;> cases m <;> cases n <;> decide

theorem washout (a b m n : Bool) (ms : List Bool) :
    (flow a b (ms++[!m,n])).2 = !(flow a b (ms++[m,n])).2 := by
  rw [append,append a b ms [m,n]]
  exact last_flip _ _ _ _

theorem hot (b m : Bool) (ms : List Bool) :
    (ms.foldl Bool.xor (F b (!m)).1) = !(ms.foldl Bool.xor (F b m).1) := by
  induction ms generalizing b with
  | nil => cases b <;> cases m <;> decide
  | cons x t ih =>
    have sw (p q r : Bool) : Bool.xor (F p q).1 r = (F (p ^^ r) q).1 := by
      cases p <;> cases q <;> cases r <;> decide
    simp only [List.foldl_cons,sw]
    exact ih _

section Ring
variable {K : Type} [CommRing K]
theorem det (l c z u : K) (hi : z*u=1) (hc : c*c=l*(1-l)) :
    (2+(z-1)*l)*(2+(u-1)*l)-(z-1)*u*c*(z-1)*c=4+l*(z+u-2) := by
  rw [show (z-1)*u*c*(z-1)*c = (z-1)*(z*u-u)*c^2 by grind,hi,
    show c^2=l*(1-l) by grind]
  grind
theorem vacancy (l u : K) : 2+(u-1)*l=2-l+l*u := by grind
theorem ternary (l : K) : (4-2*l)+l+l=4 := by grind
theorem variance (l : K) : ((-1)^2*l+0^2*(4-2*l)+1^2*l)=2*l := by grind
end Ring
#print axioms inverse
#print axioms cycle
#print axioms one
#print axioms append
#print axioms last_flip
#print axioms washout
#print axioms hot
#print axioms det
#print axioms vacancy
#print axioms ternary
#print axioms variance
end ReturnHome18.Current
