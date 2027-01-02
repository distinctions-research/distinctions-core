module

public import Std

@[expose] public section

/- Selected algebra in ReturnHome XXII, front/Front.md.
   Spectral theory, local decoders and limiting arguments are written proofs. -/
namespace ReturnHome22.Front
open Lean.Grind
set_option maxHeartbeats 1200000

section Algebra
variable {R : Type} [CommRing R]

theorem squareIdentities (a b c d : R)
    (ab : a*b = c*d) (ad : a*d = b*c) :
    b*d*(a^2-c^2)=0 ∧ a*c*(b^2-d^2)=0 := by
  have h₁ : a*b*(a*d)=c*d*(b*c) := by rw [ab, ad]
  have h₂ : a*b*(b*c)=c*d*(a*d) := by rw [ab, ad]
  grind

theorem alternate (u v w q : R)
    (h : u^2+v^2=q) (k : v^2+w^2=q) : (u-w)*(u+w)=0 := by grind

theorem mass (p q t : R) :
    (p-q)^2+4*p*q*t=p^2+q^2+2*p*q*(2*t-1) := by grind

theorem intercept (m r z : R) :
    4*r^2-(z-m-2*r)^2 = -z^2 + 2*(m+2*r)*z-(m^2+4*m*r) := by grind

theorem fullWidth (a b r : R) :
    (4*r^2-(a-2*b)^2) - (4*r^2-(a+2*b)^2)=8*b*a := by grind

theorem widthRecover (x y z w₁ w₂ w₃ : R)
    (h₁ : w₁=y+z) (h₂ : w₂=x+z) (h₃ : w₃=x+y) :
    w₁+w₂+w₃-2*w₁=2*x ∧ w₁+w₂+w₃-2*w₂=2*y ∧
    w₁+w₂+w₃-2*w₃=2*z := by grind

theorem widthUnique (x y z a b c : R)
    (ca : ∀ t u : R, 2*t=2*u → t=u)
    (h₁ : y+z=b+c) (h₂ : x+z=a+c) (h₃ : x+y=a+b) :
    x=a ∧ y=b ∧ z=c := by
  exact ⟨ca _ _ (by grind), ca _ _ (by grind), ca _ _ (by grind)⟩

theorem crossing (u v w r : R)
    (h : u+r=v+w) (p : u*r=v*w) :
    (w-u)*(v-u)=0 := by grind

theorem profilePair (u v w r : R)
    (h : u+r=v+w) (p : u*r=v*w)
    (nz : ∀ x y : R, x*y=0 → x=0 ∨ y=0) :
    (u=w ∧ v=r) ∨ (u=v ∧ w=r) := by
  have s := nz _ _ (crossing u v w r h p)
  grind

theorem cubicBound (x b h : R) :
    b^2*(4*h*(3*x-b)^2-b^2*(4*h-x*(x-b)^2)) =
    x*((b^2*(x-b)+18*h)^2+12*h*(b^3-27*h)) := by grind

end Algebra


#print axioms squareIdentities
#print axioms alternate
#print axioms mass
#print axioms intercept
#print axioms fullWidth
#print axioms widthRecover
#print axioms widthUnique
#print axioms crossing
#print axioms profilePair
#print axioms cubicBound
end ReturnHome22.Front
