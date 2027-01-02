module

public import Std

@[expose] public section

/-! A single interior center with mass v and restoring stiffness v*l.
All Schur identities are entrywise. The four probes identify a one-pole
symbol once their denominators can be cleared. -/
namespace ReturnHome17.Pole
open Lean.Grind
set_option maxHeartbeats 1000000

section Identity
variable {K : Type} [CommRing K]

def num (l a b r x : K) := (x+l)*(a+x*b)-r

theorem split (l v p q n m a b x : K) :
    v*(x+l)*(a+x*b) - (p+x*n)*(q+x*m) =
    num l (v*a-p*m-q*n+l*n*m) (v*b-n*m) ((p-l*n)*(q-l*m)) x := by
  unfold num
  grind

theorem shear (l a b p q s t c x : K) :
    c^2*(x+l)*(a+p*t+q*s+(l+x)*s*t+x*b)
       -(c*(p+(x+l)*s))*(c*(q+(x+l)*t)) =
    c^2*num l a b (p*q) x := by unfold num; grind

theorem two_by_two (a b c d : K) :
    (a*c)*(b*d)-(a*d)*(b*c)=0 := by grind

theorem residue (l a b r : K) : num l a b r (-l) = -r := by
  unfold num
  grind

def cubic (a b c d x : K) : K := a+x*(b+x*(c+x*d))

theorem normalized (l a b r h c d s x : K) :
    num l a b r x*(x+h) - num h c d s x*(x+l) =
    cubic ((a-c)*l*h-r*h+s*l) ((a-c)*(l+h)+(b-d)*l*h-r+s)
          ((a-c)+(b-d)*(l+h)) (b-d) x := by unfold cubic num; grind
end Identity

section Inverse
variable {K : Type} [Field K]
theorem linear (a b x y : K) (ne : x ≠ y) (hx : a+x*b=0) (hy : a+y*b=0) :
    a=0 ∧ b=0 := by
  have h : (x-y)*b=0 := by grind
  grind

theorem quadratic (a b c x y z : K) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a+x*(b+x*c)=0) (hy : a+y*(b+y*c)=0) (hz : a+z*(b+z*c)=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h (u : K) (hu : a+u*(b+u*c)=0) (ne : x ≠ u) :
      b+x*c+u*c=0 := by
    have p : (x-u)*(b+x*c+u*c)=0 := by grind
    grind
  obtain ⟨g,d⟩ := linear _ _ y z yz (h y hy xy) (h z hz xz)
  grind

theorem four (a b c d x y z t : K)
    (xy : x ≠ y) (xz : x ≠ z) (xt : x ≠ t)
    (yz : y ≠ z) (yt : y ≠ t) (zt : z ≠ t)
    (hx : cubic a b c d x=0) (hy : cubic a b c d y=0)
    (hz : cubic a b c d z=0) (ht : cubic a b c d t=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  unfold cubic at *
  have h (u : K) (hu : a+u*(b+u*(c+u*d))=0) (ne : x ≠ u) :
      b+x*(c+x*d)+u*(c+x*d+u*d)=0 := by
    have p : (x-u)*(b+x*(c+x*d)+u*(c+x*d+u*d))=0 := by grind
    grind
  obtain ⟨r,s,v⟩ := quadratic _ _ _ _ _ _ yz yt zt
    (h y hy xy) (h z hz xz) (h t ht xt)
  grind

def equal (l a b r h c d s x : K) : Prop :=
  num l a b r x*(x+h) = num h c d s x*(x+l)

theorem recover (l a b r h c d s x y z t : K)
    (xy : x ≠ y) (xz : x ≠ z) (xt : x ≠ t)
    (yz : y ≠ z) (yt : y ≠ t) (zt : z ≠ t)
    (hx : equal l a b r h c d s x) (hy : equal l a b r h c d s y)
    (hz : equal l a b r h c d s z) (ht : equal l a b r h c d s t) :
    a=c ∧ b=d ∧ r=s ∧ (r=0 ∨ l=h) := by
  have g (u : K) (hu : equal l a b r h c d s u) :
      cubic ((a-c)*l*h-r*h+s*l) ((a-c)*(l+h)+(b-d)*l*h-r+s)
            ((a-c)+(b-d)*(l+h)) (b-d) u=0 := by
    rw [← normalized]
    unfold equal at hu
    rw [hu]
    grind
  obtain ⟨f₀,f₁,f₂,f₃⟩ := four _ _ _ _ _ _ _ _ xy xz xt yz yt zt
    (g x hx) (g y hy) (g z hz) (g t ht)
  clear hx hy hz ht g xy xz xt yz yt zt
  have ac : a=c := by grind
  have bd : b=d := by grind
  have rs : r=s := by grind
  have rh : r*(l-h)=0 := by grind
  grind

theorem no_instantaneous (l a b r c d x y z t : K)
    (nr : r ≠ 0) (xy : x ≠ y) (xz : x ≠ z) (xt : x ≠ t)
    (yz : y ≠ z) (yt : y ≠ t) (zt : z ≠ t)
    (hx : equal l a b r l c d 0 x) (hy : equal l a b r l c d 0 y)
    (hz : equal l a b r l c d 0 z) (ht : equal l a b r l c d 0 t) : False :=
  nr (recover l a b r l c d 0 _ _ _ _ xy xz xt yz yt zt hx hy hz ht).2.2.1

theorem same_residue {I : Type} (p q : I → K) (i : I) (nz : p i ≠ 0)
    (h : ∀ j, p i*p j=q i*q j) :
    (∀ j, p j=q j) ∨ (∀ j, p j=-(q j)) := by
  have g := h i
  have e : (p i-q i)*(p i+q i)=0 := by grind
  by_cases yes : p i=q i
  · left
    intro j
    have := h j
    grind
  · right
    intro j
    have := h j
    grind

/-- Recover the local inertial change from the residue vector, inertia at
infinite frequency and pole. Old center mass is one, new is c². -/
theorem recover_mass {I : Type} (p q n s : I → K) (M B : I → I → K)
    (c l z : K) (nc : c ≠ 0) (hc : z=c^2*l)
    (ns : ∀ i, n i=c*s i) (res : ∀ i, q i-l*n i=c*p i)
    (high : ∀ i j, c^2*M i j-n i*n j=c^2*B i j) :
    (∀ i, q i=c*(p i+l*s i)) ∧ (∀ i j, M i j=B i j+s i*s j) ∧
    (∀ i, z*s i=c*(q i-c*p i)) := by
  constructor
  · intro i
    have := res i
    rw [ns] at this
    grind
  constructor
  · intro i j
    have h := high i j
    rw [ns,ns] at h
    have : c^2*(M i j-B i j-s i*s j)=0 := by grind
    grind
  · intro i
    have := res i
    rw [ns] at this
    grind

end Inverse
#print axioms split
#print axioms shear
#print axioms two_by_two
#print axioms residue
#print axioms normalized
#print axioms linear
#print axioms quadratic
#print axioms four
#print axioms recover
#print axioms no_instantaneous
#print axioms same_residue
#print axioms recover_mass
end ReturnHome17.Pole
