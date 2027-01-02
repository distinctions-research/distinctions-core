module

public import Std

@[expose] public section

/- ReturnHome XXVII. Polynomial matching identities, time integral implication
   and the information left by agreement tests. Analytic assumptions are external. -/
namespace ReturnHome27
open Lean.Grind
set_option maxHeartbeats 1800000
section
variable {F : Type} [CommRing F]
theorem radialInvariant (a b c d : F) :
    (b*d-a*c)^2-(b*c-a*d)^2 = (b^2-a^2)*(d^2-c^2) := by grind

theorem jumpSquare (A B c s j : F) (normal : c^2-s^2=1) :
    (B-j*c)^2-(A-j*s)^2 =
      (B^2-A^2)-2*j*(B*c-A*s)+j^2 := by grind

theorem radialContinuity (A B c s j : F) :
    (B-j*c)*s-(A-j*s)*c=B*s-A*c := by grind

theorem closeCorner (m n M p q r x y z : F)
    (p0 : m*p+n*q=M*r) (p1 : m*x+n*y=M*z) :
    (m*x+n*y,m*p+n*q)=(M*z,M*r) := by rw [p0,p1]

theorem relativeMass (a b x y m n : F)
    (v : a^2-x^2=1) (w : b^2-y^2=1) :
    (m*a+n*b)^2-(m*x+n*y)^2 =
    m^2+n^2+2*m*n*(a*b-x*y) := by grind

theorem reverseInCM (m n a b u v : F) (p : m*u+n*v=0) :
    m*(a-b*u)+n*(a-b*v)=(m+n)*a := by grind

theorem radialEnergy (a b r inv mu z inv2 : F) (h : r*inv=1)
    (eqn : b-a=mu*z-(mu*mu*inv)*inv2)
    (half : 2*inv2=(1:F)) :
    2*r*(b-a)=2*r*mu*z-mu^2 := by grind

theorem delayArea (A B d e p r s : F)
    (a : A=r-p*d) (b : B=r-p*e) (integral : s=B-A) :
    s= -p*(e-d) := by grind

theorem receiptBias (k p : F) :
    k-(p*p*k+(1-p)*(1-p)*k)=2*k*p*(1-p) := by grind
end

def wire : List Bool → List Bool
| [] => []
| [_] => []
| a::b::xs => (a ^^ b)::wire (b::xs)

theorem complement (xs : List Bool) :
    wire (xs.map Bool.not) = wire xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      have t : (!a ^^ !b)=(a ^^ b) := by cases a <;> cases b <;> rfl
      simp only [List.map, wire, t] at *
      exact congrArg (List.cons (a ^^ b)) ih

def restore (a : Bool) : List Bool → List Bool
| [] => [a]
| b::ys => a :: restore (a ^^ b) ys

theorem anchored (a : Bool) (xs : List Bool) :
    restore a (wire (a::xs)) = a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b ys ih =>
    have t : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl
    rw [wire, restore, t, ih]

theorem onlyTwo (a b : Bool) (xs ys : List Bool)
    (h : wire (a::xs) = wire (b::ys)) :
    a::xs=b::ys ∨ (a::xs).map Bool.not=b::ys := by
  have eqHead (u : Bool) (vs ws : List Bool)
      (e : wire (u::vs)=wire (u::ws)) : u::vs=u::ws := by
    calc
      u::vs = restore u (wire (u::vs)) := (anchored u vs).symm
      _ = restore u (wire (u::ws)) := by rw [e]
      _ = u::ws := anchored u ws
  by_cases f : a=b
  · subst b; exact Or.inl (eqHead a xs ys h)
  · have flip : (!a)=b := by cases a <;> cases b <;> simp_all
    have p := (complement (a::xs)).trans h
    simp only [List.map,flip] at p ⊢
    exact Or.inr (eqHead b _ _ p)

#print axioms radialInvariant
#print axioms jumpSquare
#print axioms radialContinuity
#print axioms closeCorner
#print axioms relativeMass
#print axioms reverseInCM
#print axioms radialEnergy
#print axioms delayArea
#print axioms receiptBias
#print axioms complement
#print axioms anchored
#print axioms onlyTwo
end ReturnHome27
