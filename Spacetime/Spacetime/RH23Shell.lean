module

public import Std

@[expose] public section
/- Selected polynomial steps in TwentyThree/shell/Shell.md.
   This file does not formalize spectral theory, integration or limits. -/
namespace ReturnHome23.Shell
open Lean.Grind
set_option maxHeartbeats 1200000

variable {R : Type} [CommRing R]

/-- Filter algebra for a single coordinate. h=(1+cos)/2. -/
theorem lowHigh (x h t : R) (hx : 2*h=1+x) :
    x*t = h*t - (1-h)*t := by grind

/-- Contribution to v · grad epsilon. Here j is a hopping strength. -/
theorem gradientTerm (x s h t j : R) (hx : 2*h=1+x) (hs : s^2+x^2=1) :
    (s*t)*(2*j*s) = 2*(h*t)*(2*j*(1-x)) := by grind

/-- Real numerator of the divergence identity in dimension d. -/
theorem divergence (d f g a e : R) (hv : a=2*f*e) :
    (d*f-g)*e-a = ((d-2)*f-g)*e := by grind

/-- Frequency-dependent version before division by (z+e)^2. -/
theorem withFrequency (d f g a e z : R) (hv : a=2*f*e) :
    (d*f-g)*(z+e)-a = ((d-2)*f-g)*(z+e)+2*z*f := by grind

/-- Integrated weight D=(d-2)*H gives the signed mismatch. -/
theorem mismatch (d h g : R) (m : g=(d-2)*h) :
    g-h=(d-3)*h := by grind

/-- The dimension-three linear analytic terms cancel in M. -/
theorem linearCancel (a b z : R) :
    -(a-b*z)+(a+b*z)-2*z*b=0 := by grind

/-- Reflection p -> 1-2p is involutive for a projector. -/
theorem reflection (p : R) (hp : p*p=p) :
    (1-2*p)*(1-2*p)=1 := by grind

/-- Cleared determinant identity for the Gaussian angular integral. -/
theorem gaussian (a b k : R) :
    (a+k*b)*(a*b*(b+k*a)) - (a*b*(k-1))^2 =
      k*a*b*(a+b)^2 := by grind

#print axioms lowHigh
#print axioms gradientTerm
#print axioms divergence
#print axioms withFrequency
#print axioms mismatch
#print axioms linearCancel
#print axioms reflection
#print axioms gaussian
end ReturnHome23.Shell

