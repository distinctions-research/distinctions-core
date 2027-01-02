module

public import Std

@[expose] public section

/- Local algebra for ReturnHome XXXIII. Integer exponents measured in units 1/32. -/
namespace ReturnHome33
open Lean.Grind
set_option maxHeartbeats 800000
variable {R : Type} [CommRing R]

theorem costs :
    (68 : Int) - 42 - 2 * 9 = 8 ∧ (32 : Int) + 20 - 42 - 9 = 1 ∧
    (64 : Int) - 42 - 9 = 13 ∧ (42 : Int) - 40 = 2 ∧ (9 : Int) - 2 * 4 = 1 := by decide

def route {T : Type} (slot : T) : List T → T × List T
 | [] => (slot, [])
 | x :: xs => let p := route x xs; (p.1, slot :: p.2)

theorem cycle {T : Type} (x y : T) (xs : List T) :
    (route x (y :: xs)).2 ++ [(route x (y :: xs)).1] = x :: y :: xs := by
  induction xs generalizing x y with
  | nil => rfl
  | cons z zs ih =>
    change x :: ((route y (z :: zs)).2 ++ [(route y (z :: zs)).1]) = _
    rw [ih]

theorem twoOrders {T : Type} (a b c : T) :
    (c,a,b) = (b,c,a) ↔ a = b ∧ b = c := by
  simp only [Prod.mk.injEq]
  grind

theorem commonGap (u v b c : R) :
   (u*b+v*c)-(u*c+v*b)=(u-v)*(b-c) := by grind

theorem delay (x y z t : R) :
  (x+t)*(z-y) - (x+t)*z + x*y = -(t*y) := by grind

-- After clearing N^2 (N+1), mean square minus square mean.
theorem spacings (n k : R) :
    n*(k*k+k) - (n+1)*k*k = k*(n-k) := by grind
theorem centralWeight (n k : R) :
    4*k*(n-k)+(n-2*k)^2=n^2 := by grind

-- Two coordinates of any coset. The function on two bits has four equiprobable values.
theorem pairVariance (a b : R) :
    (0-(a+b))^2+(2*a-(a+b))^2+(2*b-(a+b))^2+
      (2*(a+b)-(a+b))^2 = 4*(a^2+b^2) := by grind

-- Independent changes of two adjacent crossing centers enter with opposite signs.
theorem displacement (a b c x y z w : R) :
    a*(y-x)+b*(z-y)+c*(w-z) = (-a)*x+(a-b)*y+(b-c)*z+c*w := by grind
theorem affine (a b : R) :
    (a+b)-(a+2*b)-(a+3*b)+(a+4*b)=0 := by grind
theorem threshold (x y v : R) (h : v*(x-y)=0) : v*x=v*y := by grind

#print axioms costs
#print axioms cycle
#print axioms twoOrders
#print axioms commonGap
#print axioms delay
#print axioms spacings
#print axioms centralWeight
#print axioms pairVariance
#print axioms displacement
#print axioms affine
#print axioms threshold
end ReturnHome33
