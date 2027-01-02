module

public import Std

@[expose] public section

/-!
Algebraic certificate for the pressure diagnostic, without assumptions
about a field equation. X has diagonal x,y,z and yz,zx,xy entries u,v,w.
n is a unit measurement direction. G is 18 times
   6 (B:X)^2 - sum_TT (T:X)^2
with r = 3 n^T X n and s = 3 n^T X^2 n.
-/
namespace Seven
variable {R : Type} [Lean.Grind.CommRing R]

def G (t p r s : R) := 7*(3*t-r)^2-18*p+12*s-2*r^2

theorem pressureProjection (t p r s : R) :
    G t p (3*r) (3*s) =
    9*(6*(t-r)^2-(2*(p-2*s+r^2)-(t-r)^2)) := by
  unfold G
  grind

def diagonal (x y z u v w a b : R) :=
  G (x+y+z) (x^2+y^2+z^2+2*(u^2+v^2+w^2))
    (x+y+z+2*(a*b*u+b*v+a*w))
    ((x+a*w+b*v)^2+(w+a*y+b*u)^2+(v+a*u+b*z)^2)

def axial (x y z u v w : R) :=
  G (x+y+z) (x^2+y^2+z^2+2*(u^2+v^2+w^2))
    (3*x) (3*(x^2+v^2+w^2))

theorem orthogonalTriad (x y z : R) :
    (x-y)^2+(y-z)^2+(z-x)^2+(x+y+z)^2=3*(x^2+y^2+z^2) := by grind

theorem sevenDirections (x y z u v w : R) :
    8*(axial x y z u v w+axial y z x v w u+axial z x y w u v) +
    9*(diagonal x y z u v w 1 1 + diagonal x y z u v w 1 (-1) +
       diagonal x y z u v w (-1) 1 + diagonal x y z u v w (-1) (-1)) =
    1440*(x+y+z)^2 := by
  unfold axial diagonal G
  grind

theorem speedMoment (a b : R) :
    4*(6*a+3*b)=6*a+3*(6*a+4*b) := by grind

theorem pressureGauge (wave spatial : R) :
    -spatial = -(wave+spatial) + wave := by grind

#print axioms pressureProjection
#print axioms orthogonalTriad
#print axioms sevenDirections
#print axioms speedMoment
#print axioms pressureGauge
end Seven
