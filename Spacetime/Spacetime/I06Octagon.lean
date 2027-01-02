module

public import Std

@[expose] public section

/- Integer certificates for a positive crossing on an antipodally odd octagon.
   No spectral theorem, continuum limit or numerical enumeration is assumed here. -/
set_option maxHeartbeats 1000000
namespace Octagon
structure V where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq
def neg (v : V) : V := ⟨-v.a,-v.b,-v.c,-v.d⟩
def plus (v w : V) : V := ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d⟩
def twice (v : V) := plus v v
def rot (v : V) : V := ⟨-v.d,v.a,v.b,v.c⟩
def adj (v : V) : V := ⟨v.b-v.d,v.a+v.c,v.b+v.d,v.c-v.a⟩
def x (v : V) : V := ⟨v.d,v.c,v.b,v.a⟩
def z (v : V) : V := ⟨v.b,v.a,-v.d,-v.c⟩
def arm (v : V) := plus v (z v)
def encode (a b c d : Int) : V := ⟨a-d,a+d,b+c,-b+c⟩
theorem forbidden (v : V) : rot (rot (rot (rot v))) = neg v := rfl
theorem cancel (v : V) : plus v (neg v) = ⟨0,0,0,0⟩ := by simp [plus, neg];omega
theorem square (v : V) : adj (adj v) = twice v := by
  simp [adj,twice,plus];omega
theorem reflections (v : V) : x (x v) = v ∧ z (z v) = v := by simp [x,z]
theorem anticommute (v : V) : z (x v) = neg (x (z v)) := by simp [x,z,neg]
theorem sameEnergy (v : V) : x (adj v) = adj (x v) ∧ z (adj v) = adj (z v) := by
  simp [x,z,adj];omega
theorem clock (a b c d : Int) :
    adj (encode a b c d) = encode (a+b) (a-b) (c+d) (c-d) := by
  simp [adj,encode];omega
theorem swap (a b c d e f g h : Int) :
    let v := encode a b c d
    let w := encode e f g h
    plus (arm v) (x (arm w)) = twice (encode a b e f) ∧
    plus (arm (x v)) (x (arm (x w))) = twice (encode c d g h) := by
  simp [x,z,plus,twice,arm,encode];omega
theorem budget (a b x y z : Nat) (h1 : a ≤ x) (h2 : a ≤ y)
    (h3 : b ≤ y) (h4 : b ≤ z) : 3*(a+b) ≤ 2*(x+y+z) := by omega
theorem aperture {R : Type} [Lean.Grind.CommRing R] (l m n p c d : R) :
    (1-c*n-3*p)*(d*l+3*m) - (1-d*n-3*p)*(c*l+3*m) =
    (d-c)*(l-3*(l*p-m*n)) := by grind
theorem echo {R : Type} [Lean.Grind.CommRing R] (u v x y : R) :
    u*(x+2*y)+v*y - ((u+2*v)*x+v*y) = 2*(u*y-v*x) := by grind
#print axioms forbidden
#print axioms cancel
#print axioms square
#print axioms reflections
#print axioms anticommute
#print axioms sameEnergy
#print axioms clock
#print axioms swap
#print axioms budget
#print axioms aperture
#print axioms echo
end Octagon
