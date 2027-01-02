module

public import Std

@[expose] public section

/- Algebraic controls for the ReturnHome XIX comparison and encounter bands.
   Energies, hopping magnitudes and probabilities below enter as scalars.
   The reduction of the operator problem is in scatter/Scatter.md. -/
namespace ReturnHome19.Scatter
open Lean.Grind
set_option maxHeartbeats 1000000

-- An amplitude is a basis label and a phase exponent modulo four.
abbrev Ray := Fin 4 × Fin 4

def A (a : Bool) (r : Ray) : Ray :=
  (r.1+1, r.2 + if a then 2*r.1 else 0)

def B (b : Bool) (r : Ray) : Ray :=
  (r.1+(if b then 1 else 0), r.2-r.1)

def gate (a b : Bool) (r : Ray) : Ray :=
  (r.1,r.2+(if a && b then 3 else 1))

theorem weyl : ∀ a b (i j : Fin 4), A a (B b (i,j)) = gate a b (B b (A a (i,j))) := by decide
theorem permA : ∀ a (i j k l : Fin 4), A a (i,j) = A a (k,l) → (i,j) = (k,l) := by decide
theorem permB : ∀ b (i j k l : Fin 4), B b (i,j) = B b (k,l) → (i,j) = (k,l) := by decide
theorem fourth (D : Nat) (e : D % 4 = 0 ∨ (3*D) % 4 = 0) :
    ∃ m, D = 4*m := by
  exact ⟨D/4,by omega⟩

section Ring
variable {K : Type} [CommRing K]
def coeff (u v l z : K) : K :=
  4*(2*u+4*v*l*z)^2+(2*u+4*v*l*z)*(u+2*v*z)
def quad (u v l : K) : K :=
  coeff u v l 1 + 2*coeff u v l 0 + coeff u v l (-1)

theorem contrast (u v l : K) : quad u v l-quad u v (-l)=32*v^2*l := by
  unfold quad coeff
  grind

theorem threshold (u v z : K) : 2*u-2*(u+2*v*z) = -4*v*z := by grind

theorem port (x y z h s : K) :
    z*(x*z*s+y*h)-h*(x*h*s+y*z)=x*(z^2-h^2)*s := by grind

theorem pair (A t e h : K) (he : e*h=A) (hh : h^2=A-t^2) :
    e^2*(A-t^2)=A^2 := by grind

theorem continuumGap (A t : K) :
    A^2-4*t^2*(A-t^2)=(A-2*t^2)^2 := by grind

theorem normTail (A t : K) :
    (A-t^2)-(A-2*t^2)-t^2=0 := by grind

theorem oddEqual (a b c : K) (h : a*b=1) :
    c^2*a*b=c^2 := by grind

theorem nearMiss (d : K) :
    (2*d+1)*(2*d+3)-2*(2*d-1)*(2*d+3)+(2*d-1)*(2*d+1)=8 := by grind

theorem curvature (p : K) : 4+8*(p-1)=4*(2*p-1) := by grind
theorem quadrature (u v c : K) :
    quad u v c=72*u^2+16*v^2*(8*c^2+c) := by
  unfold quad coeff
  grind

theorem binding (u v c z : K) :
    (2*u+4*v*c*z)-2*(u+2*v*z)=4*v*(c-1)*z := by grind

theorem thresholdSlope (v c : K) :
    4*v*c - (4*c-2)*v = 2*v := by grind
end Ring

section Field
variable {K : Type} [Field K]

theorem blind (u v l : K) (hv : v ≠ 0) (hc : (32:K) ≠ 0)
    (h : quad u v l=quad u v (-l)) : l=0 := by
  have he := contrast u v l
  grind

theorem residue (A a : K) (h : A-a ≠ 0) (hc : (2:K) ≠ 0)
    (hn : A-2*a ≠ 0) :
    (A-2*a)/(2*(A-a))*(1+A/(A-a)/(1-a/(A-a)))=1 := by
  have hq : 1-a/(A-a) ≠ 0 := by grind
  grind
theorem commonReal (u v c d : K) (hv : v ≠ 0)
    (h16 : (16:K) ≠ 0) (hn : 8*(c+d)+1 ≠ 0)
    (h : quad u v c = quad u v d) : c = d := by
  rw [quadrature, quadrature] at h
  have hp : 16*v^2*(c-d)*(8*(c+d)+1)=0 := by grind
  grind
end Field
#print axioms quadrature
#print axioms binding
#print axioms thresholdSlope
#print axioms commonReal

#print axioms weyl
#print axioms permA
#print axioms permB
#print axioms fourth
#print axioms contrast
#print axioms threshold
#print axioms port
#print axioms pair
#print axioms continuumGap
#print axioms normTail
#print axioms oddEqual
#print axioms nearMiss
#print axioms curvature
#print axioms blind
#print axioms residue
end ReturnHome19.Scatter
