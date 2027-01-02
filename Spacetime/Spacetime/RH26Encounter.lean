module

public import Std

@[expose] public section

/- Selected polynomial and finite-step implications in RH26, independent
   of analytic existence and of the physical interpretation of the source. -/
namespace ReturnHome26
open Lean.Grind
set_option maxHeartbeats 3200000
variable {K : Type} [CommRing K]

theorem gramSum (a b va vb diff plus : K)
    (p : va=4*a+5) (q : vb=4*b)
    (r : diff+plus=2*(a+b)) (h : diff=2) :
    2*(va+vb)-18=4*plus := by grind

theorem gramDerivatives (W dW x y z c d : K) :
    (2*W)*(4*W)*(4*W) = 32*W^3 ∧
    (x=0 → 2*dW*x+4*W*y=4*W*y) ∧
    (x=0 → y=0 → c*x+d*y+4*W*z=4*W*z) := by grind

theorem exchange (a b u v : K) (sum : u+v=a+b) (diff : u-v=b-a) :
    2*u=2*b ∧ 2*v=2*a := by grind

theorem staticPressure (x k v : K) (a : k=2*x+5) (b : 2*v=4*x+5) :
    2*(k-v)=5 ∧ 2*(k+v)=8*x+15 := by grind

theorem recoil (s d : K) (a : 8*s=5) (b : d=2) :
    4+8*s=3^2 ∧ 2*d=2^2 := by grind

def first (z : K × K × K) : K × K × K := (-z.2.1,z.1,z.2.2)
def second (z : K × K × K) : K × K × K := (-z.2.2,z.2.1,z.1)
def pair (z : K × K × K) := second (first z)
theorem closedSix (a b c : K) : pair (pair (pair (a,b,c))) = (a,b,c) := by
  simp [pair, first, second]
  grind
theorem otherSix (z : K × K × K) :
    first (second (first (second (first (second z))))) = z := by
  rcases z with ⟨a,b,c⟩
  simp [first, second]
  grind

theorem pairing (a b p q c s : K) (circle : c^2+s^2=1) :
    (c*a-s*b)*(s*p+c*q)-(c*p-s*q)*(s*a+c*b) = a*q-p*b := by grind

theorem transportedNorm (a b c s : K) (circle : c^2+s^2=1) :
    (c*a-s*b)^2+(s*a+c*b)^2=a^2+b^2 := by grind

theorem contactAngle (rate mass g speed : K) (h : rate*mass=g*speed^2) :
    rate*mass*mass = g*speed^2*mass := by grind

theorem forceAtOnset (a k x : K) (p : -(a*k)*x=a*k*x) :
    2*a*k*x=0 := by grind

theorem driftSeparation (k l x y : K) :
    (y*(4-x)+x*(4-y))-(x*(4-x)+y*(4-y))=(x-y)^2 ∧
    2*k*(x-y)^2+2*l*(y-x)^2=2*(k+l)*(x-y)^2 := by grind

theorem balance (g x y : K) (p : x+g*y=0) : x= -g*y := by grind

theorem binaryWrite (p q y z : Bool)
    (h : (p != q) = (y != z)) : ((p != q) != (y != z)) = false := by
  simp [h]

#print axioms gramSum
#print axioms gramDerivatives
#print axioms exchange
#print axioms staticPressure
#print axioms recoil
#print axioms closedSix
#print axioms otherSix
#print axioms pairing
#print axioms transportedNorm
#print axioms contactAngle
#print axioms forceAtOnset
#print axioms driftSeparation
#print axioms balance
#print axioms binaryWrite
end ReturnHome26
