module

public import Std

@[expose] public section

/- Selected finite algebra in cone/Cone.md. The spectral and channel
   arguments, integrals and asymptotic limits are proved in prose. -/
namespace ReturnHome24.Cone
open Lean.Grind
set_option maxHeartbeats 3200000

section Algebra
variable {K : Type} [CommRing K]

/-- Scalar Schur denominator, with 14 outward links. -/
theorem schur (z h : K) :
    z*(z^2-1) - (14*z+h) = z^3-15*z-h := by grind

/-- On one axis the cosine-square terms cancel in r squared. -/
theorem axial (b s x u : K) (circle : s^2+x^2=1) :
    (b+x)^2+s^2+u = (1+b^2+u)+2*b*x := by grind

/-- Cleared ninth-order coefficient, from the third and sixth amplitudes. -/
theorem interference (a b c : K) (ha : 3*a=c) (hb : 180*b=c^2) :
    270*(2*a*b)=c^3 := by grind

def numer (e h : K) := (3400-2*h^2)*e^2+(h^3-740*h)*e-44*h^2-2000

/-- Reduction modulo the cubic, after clearing denominators. -/
theorem residue (e h : K) (root : h=e^3-15*e) :
    (3*e^2-15)^3 * numer e h =
    27*(h^2-500)^2*(e^2-1)^2 := by
  rw [root]
  unfold numer
  grind

/-- The sum of the three numerators yields 64/(9*(500-h^2))
    after division by 27*(h^2-500)^2. -/
theorem residueSum (a b d h : K)
    (s : a+b+d=0) (sq : a^2+b^2+d^2=30) :
    numer a h + numer b h + numer d h = 3*64*(500-h^2) := by
  unfold numer
  grind

end Algebra

section Order
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

inductive Corner where
  | top | x | y | z | nx | ny | nz | bottom
  deriving DecidableEq

def signed (a b d : K) : Corner → K
  | .top => a+b+d
  | .x => -a+b+d
  | .y => a-b+d
  | .z => a+b-d
  | .nx => a-b-d
  | .ny => -a+b-d
  | .nz => -a-b+d
  | .bottom => -a-b-d

/-- Two distinct corners with the same positive value must each
    have exactly one negative sign. -/
theorem repeated (a b d : K) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (p q : Corner) (ne : p≠q)
    (eq : signed a b d p = signed a b d q) (pos : 0<signed a b d p) :
    p = .x ∨ p = .y ∨ p = .z := by
  cases p <;> cases q <;> simp [signed] at * <;> grind

/-- Three distinct zero momenta force all four coefficients equal. -/
theorem threeZeros (a b d m : K) (ha : 0<a) (hb : 0<b) (hd : 0<d) (hm : 0<m)
    (p q r : Corner) (n1 : p≠q) (n2 : q≠r) (n3 : r≠p)
    (ep : signed a b d p = m) (eq : signed a b d q = m)
    (er : signed a b d r = m) :
    a=m ∧ b=m ∧ d=m := by
  have u := repeated a b d ha hb hd p q n1 (by grind) (by grind)
  have v := repeated a b d ha hb hd q r n2 (by grind) (by grind)
  have w := repeated a b d ha hb hd r p n3 (by grind) (by grind)
  grind [signed]

end Order

#print axioms schur
#print axioms axial
#print axioms interference
#print axioms residue
#print axioms residueSum
#print axioms repeated
#print axioms threeZeros
end ReturnHome24.Cone
