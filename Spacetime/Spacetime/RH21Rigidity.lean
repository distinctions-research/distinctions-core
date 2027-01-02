module

public import Std

@[expose] public section

/-! ReturnHome XXI. Selected scalar algebra and support dimensions for the
folded junction. The spectral and information-theoretic theorems remain
paper proofs. -/
namespace ReturnHome21.Rigidity
open Lean.Grind
set_option maxHeartbeats 1000000

section Scalar
variable {K : Type} [CommRing K]

/-- Product of the two quadratic factors. -/
theorem paired (z g : K) :
    (z^2+g*z-2)*(z^2-g*z-2) = z^4-(4+g^2)*z^2+1+3 := by grind

/-- Odd numerator of the home quadratic contribution. -/
theorem opposite (z g : K) :
    (z+g)*(z^2-g*z-2) - (z-g)*(z^2+g*z-2) = -4*g := by grind

/-- After the common denominator is cleared, the odd part
    has constant numerator. -/
theorem homeOdd (z g q : K) :
    ((z+g)*(z^2-g*z-2) - (z-g)*(z^2+g*z-2))*q +
      2*((z^3-z*g^2-2*z+g)-(z^3-z*g^2-2*z-g))*(q+3) = 12*g := by
  rw [opposite]
  grind

/-- Use x=e² and y=1/x for a quartic root e. -/
theorem matching (x y g : K) (h : x*y=1) (r : x+y=4+g^2) :
    (x-y)^2=(g^2+2)*(g^2+6) := by
  have aux : (x+y)^2=(4+g^2)^2 := by rw [r]
  grind

/-- Product of the two spectral weights after clearing
    9(x−y)^2. -/
theorem residue (x y g b : K)
    (h : x*y=1) (r : x+y=4+g^2) (s : b^2=g^2*y) :
    (2-y+b)*(2-y-b)=3 := by
  have aux : (x+y)*y=(4+g^2)*y := by rw [r]
  grind

/-- Visibility lost at the two orientation pairs. -/
theorem visibility (a b η F : K) (h : 6*η=2+2*a+2*b) (u : 2*F=1+η) :
    12*F=8+2*a+2*b := by grind
end Scalar

/-- Rank price of a matched pair of spectral subspaces. -/
theorem ranks (p m k : Nat) (a : k ≤ p) (b : k ≤ m) :
    k ≤ min p m ∧ 2*k ≤ p+m := by omega

/-- Full support in a nonzero paired spectrum is impossible. -/
theorem full (p m k : Nat) (a : k ≤ p) (b : k ≤ m) (c : p+m ≤ k) :
    p=0 ∧ m=0 := by omega

#print axioms paired
#print axioms opposite
#print axioms homeOdd
#print axioms matching
#print axioms residue
#print axioms visibility
#print axioms ranks
#print axioms full
end ReturnHome21.Rigidity
