module

public import Std

@[expose] public section

namespace Mirror
variable {R : Type} [Lean.Grind.CommRing R]
-- In wave coordinates the 22 entry for the concatenation
-- of A and reversed B is a symmetric bilinear expression.
-- Reversal is J adj(A) J, where J exchanges the two waves.
-- For A=[a b;c d], A^R=[a -c;-b d].
theorem equalDenominator (b d f h : R) :
    (-f)*b + h*d = (-b)*f + d*h := by grind
def midpoint (x y : Bool) := (xor x y, x)
theorem three (x y : Bool) :
    let p := midpoint x y
    let q := midpoint p.1 p.2
    midpoint q.1 q.2 = (x,y) := by decide +revert
theorem signs (x y k l : Bool) :
    let p := midpoint x y
    xor (and l p.1) (and (xor k l) p.2) =
      xor (and k x) (and l y) := by decide +revert
#print axioms equalDenominator
#print axioms three
#print axioms signs
end Mirror

-- 3-sun with ports p,q and unused tip r, central triangle u,v,w.
-- h is the previous amplitude and k the next. No division in the certificate.
namespace Sun
variable {R : Type} [Lean.Grind.CommRing R]
theorem port (p q r u v w h k : R)
    (hp : h+u+v=0) (hq : k+v+w=0)
    (hr : r+u+w=0)
    (hu : u-v-w-p-r=0) (hv : v-u-w-p-q=0) (hw : w-u-v-q-r=0) :
    3*(q+p) = 0 ∧ 6*(k-p-h) = 0 := by
  grind
theorem solve (p h : R) :
    let q := -p
    let k := p+h
    let v := -p-2*h
    let u := p-h
    let w := -2*p-h
    let r := p+2*h
    (3*h+u+v=0) ∧ (3*k+v+w=0) ∧ (r+u+w=0) ∧
    (u-v-w-3*p-r=0) ∧ (v-u-w-3*p-3*q=0) ∧ (w-u-v-3*q-r=0) := by
  grind
#print axioms port
#print axioms solve
end Sun
