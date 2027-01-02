module

public import Std

@[expose] public section

namespace ReturnHome34
open Lean.Grind
set_option maxHeartbeats 600000
variable {T : Type}

def dropAt : Nat → List T → Option (T × List T)
| _, [] => none
| 0, a :: xs => some (a,xs)
| n+1, x :: xs => (dropAt n xs).map (fun p => (p.1,x::p.2))

theorem recover (left right : List T) (a : T) :
    dropAt left.length (left ++ (a :: right)) = some (a, left ++ right) := by
  induction left with
  | nil => rfl
  | cons b ys ih => simp [dropAt,ih]

-- Positive integer delay widths. Walk left from the final slot.
def findSlot : Nat → List Nat → Option Nat
| _, [] => none
| x, w :: ws => if x < w then some 0 else
     (findSlot (x-w) ws).map Nat.succ

theorem tile (left right : List Nat) (x w : Nat) (hx : x < w) :
    findSlot (left.sum + x) (left ++ w :: right) = some left.length := by
  induction left with
  | nil => simp [findSlot,hx]
  | cons a ys ih =>
    have h : ¬ (a + ys.sum + x < a) := by omega
    have e : a + ys.sum + x - a = ys.sum + x := by omega
    simp only [List.sum_cons,List.cons_append,List.length_cons,findSlot,h, ite_false,e,ih]
    rfl

theorem sameOutput (w : List T) (a b : T) :
    a :: (w ++ [b]) = (a :: w) ++ [b] := by rfl

theorem failAtEnd (xs : List Nat) (x : Nat) :
    findSlot (xs.sum + x) xs = none := by
  induction xs with
  | nil => rfl
  | cons a ys ih =>
    have h : ¬ (a + ys.sum + x < a) := by omega
    have e : a + ys.sum + x - a = ys.sum + x := by omega
    simp only [List.sum_cons,findSlot,h,ite_false,e,ih]
    rfl

variable {R : Type} [CommRing R]
theorem delay (b t u d : R) :
   (d + b*t) - b*u = d + b*(t-u) := by grind
theorem shifted (b t r u : R) :
   b*(t-(u+(1-r)*(t-u)))=(b*r)*(t-u) := by grind
theorem polar (b t u z v d : R) :
   v*(d+b*t)+z*(d+b*u)=(v+z)*d+b*(v*t+z*u) := by grind
theorem slide (a b c t s d : R) :
   (a*(t+d)+c*(s-d))-(b*(t+d)+c*(s-d)) =
   (a*t+c*s)-(b*t+c*s)+(a-b)*d := by grind
theorem coupled (x : R) (e : x*x=5) :
   (5+2*x)*(x-2)^2 = 5-2*x := by grind
theorem asymptoticCoefficient (s : R) :
   (s+1)+(s+s*s)*(s*s)-(1-s*s)^2 = s*(1+s)^2 := by grind

#print axioms recover
#print axioms tile
#print axioms sameOutput
#print axioms failAtEnd
#print axioms delay
#print axioms shifted
#print axioms polar
#print axioms slide
#print axioms coupled
#print axioms asymptoticCoefficient
end ReturnHome34
