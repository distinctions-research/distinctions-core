module

public import Std

@[expose] public section

/-! On-site probing of a positive quadratic system. This file assumes
a force balance and inverse columns. No differential or spectral claims. -/
namespace ReturnHome17.Probe
open Lean.Grind
set_option maxHeartbeats 1000000

section Ring
variable {K : Type} [CommRing K]

/-- s is the original local reading including the bias, y the spectator
response after screening, r is the diagonal static Green entry. -/
theorem screened (s y r l : K) (hy : y=l*(s-r*y)) :
    (1+l*r)*y=l*s ∧ r*y^2+l*(s-r*y)^2=s*y := by
  constructor
  · grind
  · calc
      _ = r*y^2+(l*(s-r*y))*(s-r*y) := by grind
      _ = _ := by rw [← hy]; grind

theorem price (s y r l : K) (hy : y=l*(s-r*y)) :
    (1+l*r)*(r*y^2+l*(s-r*y)^2)=l*s^2 := by
  obtain ⟨a,b⟩ := screened s y r l hy
  rw [b]
  calc
    _ = s*((1+l*r)*y) := by grind
    _ = _ := by rw [a]; grind

theorem det2 (a b g l m : K) :
    (1+l*a)*(1+m*b)-l*m*g^2=1+l*a+m*b+l*m*(a*b-g^2) := by grind

theorem updated2 (a b g l m y : K)
    (hy : (1+l*a)*(y-b) = -l*g^2) :
    (1+l*a)*(1+m*y)=(1+l*a)*(1+m*b)-l*m*g^2 := by grind

theorem displacement (G q z x : K) (tuned : z=q*(1+z*G)) (D : K)
    (nz : (1+z*G)*D=1) :
    z*D=q ∧ (1+q*(x-G))*(1+z*G)=1+z*x := by grind

theorem reciprocal (G q z x y : K) (tuned : z=q*(1+z*G))
    (hyp : (1+z*x)*y=1) :
    (1+q*(x-G))*(z*y)=q := by
  calc
    _ = q*((1+z*x)*y) := by grind
    _ = _ := by rw [hyp]; grind

/-- Force balance for the change of a column G_j when l e_i e_i^T
is added. k is the row and t the i-th entry of that new column. -/
theorem update_row (a b l t u v : K)
    (ok : (1+l*a)*t=b) :
    (u-l*t*v)+l*v*(b-l*t*a)=u := by grind

theorem update_entry (a b l t : K) (ok : (1+l*a)*t=b) :
    b-l*t*a=t := by grind

theorem principal (a b g l t : K) (ok : (1+l*a)*t=g) :
    (1+l*a)*((b-l*t*g)-b) = -l*g^2 := by grind

theorem corner (a b c d x y t : K)
    (inv : a*x+b*y=1) (off : c*x+d*y=0) (load : t=a*d-b*c) :
    t*x=d ∧ t*y= -c := by grind

/-- If a potential and its inverse change by congruence, the
Jacobian and root-squared Jacobian cancel in a 2x2 scalar test. -/
theorem congruence (a b d l t : K) :
    (a*l^2)*(d+2*b*t+a*t^2)-(l*(b+a*t))^2=l^2*(a*d-b^2) := by grind
end Ring

section Field
variable {K : Type} [Field K]

theorem recover_offdiag (a b g h l t v : K)
    (nz : l ≠ 0) (one : (1+l*a)*(t-b) = -l*g^2)
    (two : (1+l*a)*(v-b) = -l*h^2) (eq : t=v) :
    g^2=h^2 ∧ (g=h ∨ g= -h) := by
  have q : l*(g^2-h^2)=0 := by grind
  have e : (g-h)*(g+h)=0 := by grind
  grind

theorem recover_static (u v a b l k : K)
    (nl : l ≠ 0) (nk : k ≠ 0) (ne : l ≠ k)
    (hl : l*u*(1+l*b)=l*v*(1+l*a))
    (hk : k*u*(1+k*b)=k*v*(1+k*a)) :
    u=v ∧ (u=0 ∨ a=b) := by
  have p : l*(u-v+l*(u*b-v*a))=0 := by grind
  have q : k*(u-v+k*(u*b-v*a))=0 := by grind
  have h : (l-k)*(u*b-v*a)=0 := by grind
  grind

theorem recover_amplitude (s t : K) (h : s^2=t^2)
    (same_orientation : s+t ≠ 0) : s=t := by
  have eq : (s-t)*(s+t)=0 := by grind
  grind

structure SumLaw (I K : Type) [Field K] where
  sum : (I → K) → K
  scale : ∀ (u : K) v, sum (fun i => u*v i) = u*sum v

/-- A and B are common force amplitudes. Normalizing the two profiles
allows the componentwise equality of forces to identify the shape. -/
theorem recover_shape {I : Type} (f : SumLaw I K) (a h : I → K)
    (A B : K) (nz : A ≠ 0) (na : f.sum a=1) (nh : f.sum h=1)
    (forces : ∀ i, A*a i=B*h i) :
    A=B ∧ a=h := by
  have q : (fun i => A*a i) = (fun i => B*h i) := funext forces
  have r := congrArg f.sum q
  rw [f.scale,f.scale,na,nh] at r
  have e : A=B := by grind
  refine ⟨e,?_⟩
  funext i
  have := forces i
  grind

theorem recover_load {I : Type} (f : SumLaw I K) (a h : I → K)
    (g : (I → K) → K) (A B : K)
    (nz : A*g a ≠ 0) (na : f.sum a=1) (nh : f.sum h=1)
    (forces : ∀ i, A*g a*a i=B*g h*h i) :
    A=B ∧ a=h := by
  obtain ⟨e,s⟩ := recover_shape f a h _ _ nz na nh forces
  rw [← s] at e
  have := show (A-B)*g a=0 by grind
  grind

end Field
#print axioms screened
#print axioms price
#print axioms det2
#print axioms updated2
#print axioms displacement
#print axioms reciprocal
#print axioms update_row
#print axioms update_entry
#print axioms principal
#print axioms corner
#print axioms congruence
#print axioms recover_offdiag
#print axioms recover_static
#print axioms recover_amplitude
#print axioms recover_shape
#print axioms recover_load
end ReturnHome17.Probe
