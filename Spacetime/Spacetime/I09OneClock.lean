module

public import Std

@[expose] public section

/- Idle IX. Finite consequences of the one-clock test.
   The continuum scattering representation, the contact resolvent limit,
   spectral separation and existence of a tuned resonance are not proved
   here. In particular, all shell equations are stated as hypotheses. -/
set_option maxHeartbeats 1500000
open Lean.Grind Std
namespace OneClock
section Shell
variable {K : Type} [Field K] [IsCharP K 0]

-- Cancellation along any one ladder of energies spaced by the gap.
theorem energyLadder (p q : Nat → K) (h : p 0=q 0)
    (hs : ∀ j, p (j+1)+p j=q (j+1)+q j) : ∀ j, p j=q j := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih => have := hs j; grind

-- The cross product of the two contact weights detects unequal L.
-- a,b are the square roots at the two incident momenta.
theorem unequalWeights (a b H1 H2 L1 L2 : K)
    (ha : 3*a*H1=a-2) (hb : 3*b*H2=b-2)
    (hc : 3*a*L1=a+2) (hd : 3*b*L2=b+2) :
    9*a*b*(H2*L1-H1*L2)=4*(b-a) := by grind

theorem unequalRatio (a b H1 H2 L1 L2 x : K)
    (hne : a≠b) (ha : 3*a*H1=a-2) (hb : 3*b*H2=b-2)
    (hc : 3*a*L1=a+2) (hd : 3*b*L2=b+2)
    (hx : x^2*(H2*L1)=H1*L2) : x≠1 := by
  have := unequalWeights a b H1 H2 L1 L2 ha hb hc hd
  grind

-- If even the relative phase is specified no inequality is needed.
theorem fixedPhase (x t r : K) (hx : x≠1)
    (h : t-r=1) (k : t-x*r=1) : r=0 ∧ t=1 := by grind

-- Pure algebra before the outgoing flux inequality is used.
theorem factor (P b C x : K)
    (hl : P-1-C=0) (hh : P-1+(x^2-1)*b-x*C=0) :
    (x-1)*((x+1)*b-(P-1))=0 := by grind

theorem realParts (a b c d x : K)
    (hl : (a-c)^2+(b-d)^2=1)
    (hh : (a-x*c)^2+(b-x*d)^2=1) :
    let P := a^2+b^2+c^2+d^2
    let C := 2*(a*c+b*d)
    P-1-C=0 ∧ P-1+(x^2-1)*(c^2+d^2)-x*C=0 := by grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem squareZero (a b : K) : a^2+b^2=0 ↔ a=0 ∧ b=0 := by
  have ha := OrderedRing.sq_nonneg (a:=a)
  have hb := OrderedRing.sq_nonneg (a:=b)
  have hp : a≠0 → 0<a^2 := fun h => OrderedRing.sq_pos h
  have hq : b≠0 → 0<b^2 := fun h => OrderedRing.sq_pos h
  grind

-- After optimizing fringe phase, dist is the squared distance of
-- the two unnormalized conditional environment vectors and miss is
-- all probability outside the two successful hand states.
omit [IsCharP K 0] in
theorem contrast (p q miss dist : K)
    (hm : 0≤miss) (hd : 0≤dist)
    (hn : p+q+miss=1) (hc : p+q-dist=1) :
    miss=0 ∧ dist=0 ∧ p+q=1 := by grind

theorem balanced (p q : K) (hn : p+q=1) (hc : 1≤4*p*q) :
    2*p=1 ∧ 2*q=1 := by
  have h : (p-q)^2=1-4*p*q := by grind
  have h1 := OrderedRing.sq_nonneg (a:=p-q)
  have h2 : p-q≠0 → 0<(p-q)^2 := fun z => OrderedRing.sq_pos z
  have hs : (p-q)^2 ≤ 0 := by rw [h]; grind
  have h3 : p-q=0 := by grind
  grind

-- x=1/xi, b=|r|² and C=2 Re(conj(t) r). P includes only the two
-- original elastic rays, so other possible outcomes are permitted.
theorem fluxTrap (P b C x : K) (hx : 0<x) (hne : x≠1)
    (hb : 0≤b) (hp : P≤1)
    (hl : P-1-C=0) (hh : P-1+(x^2-1)*b-x*C=0) :
    b=0 ∧ P=1 ∧ C=0 := by
  have hf := factor P b C x hl hh
  have hg : (x+1)*b=P-1 := by grind
  have hw := OrderedRing.mul_pos_iff (a:=x+1) (b:=b)
  grind

-- A fully real encoding of the two elastic amplitudes t=a+i b,
-- r=c+i d. The relative phase has been left unknown.
theorem noDeflection (a b c d x : K) (hx : 0<x) (hne : x≠1)
    (hp : a^2+b^2+c^2+d^2≤1)
    (hl : (a-c)^2+(b-d)^2=1)
    (hh : (a-x*c)^2+(b-x*d)^2=1) :
    c=0 ∧ d=0 ∧ a^2+b^2=1 := by
  have ⟨h1,h2⟩ := realParts a b c d x hl hh
  have h3 := OrderedRing.sq_nonneg (a:=c)
  have h4 := OrderedRing.sq_nonneg (a:=d)
  have h5 := fluxTrap _ _ _ _ hx hne (by grind) hp h1 h2
  obtain ⟨u,v⟩ := (squareZero c d).mp h5.1
  grind

-- In the physical phase convention, t-r=1 and t-x*r is an
-- unknown unit complex number u+i v. Even that offset disappears.
theorem passive (a b c d x u v : K) (hx : 0<x) (hne : x≠1)
    (hp : a^2+b^2+c^2+d^2≤1)
    (hl : a-c=1) (hi : b-d=0)
    (hh : a-x*c=u) (hj : b-x*d=v) (hu : u^2+v^2=1) :
    a=1 ∧ b=0 ∧ c=0 ∧ d=0 ∧ u=1 ∧ v=0 := by
  have := noDeflection a b c d x hx hne hp (by grind) (by grind)
  grind
-- Finite stability statement. If each real shell identity has
-- residual in [-e,e], then |x-1| b ≤ e. No approximation of the
-- analytic passage from pulse data to shell residuals is claimed.
omit [IsCharP K 0] in
theorem stable (P b C x e : K) (hx : 0<x) (hb : 0≤b) (hp : P≤1)
    (hl : -e≤P-1-C ∧ P-1-C≤e)
    (hh : -e≤P-1+(x^2-1)*b-x*C ∧ P-1+(x^2-1)*b-x*C≤e) :
    -e ≤ (x-1)*b ∧ (x-1)*b ≤ e := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hl.1 (Std.le_of_lt hx)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hl.2 (Std.le_of_lt hx)
  have h3 : P-1+(x^2-1)*b-x*C-x*(P-1-C)=
      (x+1)*((x-1)*b)+(x-1)*(1-P) := by grind
  have h4 : (x+1)*e=e+x*e := by grind
  have h5 : (x+1)*(-e)= -e-x*e := by grind
  have hz := OrderedRing.mul_nonneg_iff (a:=x-1) (b:=1-P)
  have hn := OrderedRing.mul_nonneg_iff (a:=1-x) (b:=1-P)
  have hn' : (1-x)*(1-P) = -((x-1)*(1-P)) := by grind
  have h6 := OrderedRing.mul_nonneg_iff (a:=x-1) (b:=b)
  have h7 := OrderedRing.mul_nonneg_iff (a:=1-x) (b:=b)
  have h8 : (1-x)*b= -((x-1)*b) := by grind
  have h9 : 0≤e := by grind
  have h10 := OrderedRing.mul_pos_iff (a:=x+1) (b:=(x-1)*b-e)
  have h11 := OrderedRing.mul_pos_iff (a:=x+1) (b:= -e-(x-1)*b)
  have h12 : (x+1)*((x-1)*b-e)=(x+1)*((x-1)*b)-(x+1)*e := by grind
  have h13 : (x+1)*(-e-(x-1)*b)=(x+1)*(-e)-(x+1)*((x-1)*b) := by grind
  grind
end Shell

namespace Contact
-- The orientation order is 00,01,10,11. Each single turn changes
-- work state 01 to 10. Each double turn keeps the work state.
-- Extra exits are counted separately at each orientation, with their
-- full diagonal degrees. The test vector is zero on those exits.
structure Routes where
  a : Int   -- 00 to 01
  b : Int   -- 00 to 10
  c : Int   -- 00 to 11
  d : Int   -- 01 to 10
  e : Int   -- 01 to 11
  f : Int   -- 10 to 11
deriving DecidableEq
structure V where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq
def z : V := ⟨0,0,0,0⟩
def LL : V := ⟨1,1,1,1⟩
def HL : V := ⟨1,1,-1,-1⟩
def LH : V := ⟨1,-1,1,-1⟩
def HH : V := ⟨1,-1,-1,1⟩
def joint : Routes := ⟨0,0,2,2,0,0⟩
def old : Routes := ⟨2,2,0,0,2,2⟩
def dot (x y : V) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def sub (x y : V) : V := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def scale (k : Int) (x : V) : V := ⟨k*x.a,k*x.b,k*x.c,k*x.d⟩
def allowed (g : Routes) (h : V) :=
  0≤g.a ∧ 0≤g.b ∧ 0≤g.c ∧ 0≤g.d ∧ 0≤g.e ∧ 0≤g.f ∧
  0≤h.a ∧ 0≤h.b ∧ 0≤h.c ∧ 0≤h.d
-- x and y are amplitudes in the input and interchanged payload sectors.
def lap (g : Routes) (h x y : V) : V :=
  ⟨g.a*(x.a-y.b)+g.b*(x.a-y.c)+g.c*(x.a-x.d)+h.a*x.a,
   g.a*(x.b-y.a)+g.d*(x.b-x.c)+g.e*(x.b-y.d)+h.b*x.b,
   g.b*(x.c-y.a)+g.d*(x.c-x.b)+g.f*(x.c-y.d)+h.c*x.c,
   g.c*(x.d-x.a)+g.e*(x.d-y.b)+g.f*(x.d-y.c)+h.d*x.d⟩
def change (g : Routes) (h x : V) := sub (lap g h x z) (lap old z x x)

theorem lowCost (g : Routes) (h : V) :
    dot LL (change g h LL) = 2*(g.a+g.b+g.e+g.f)+h.a+h.b+h.c+h.d := by
  simp [change,dot,LL,old,lap,z,sub]; omega

theorem noSingle (g : Routes) (h : V) (ha : allowed g h)
    (hl : dot LL (change g h LL)=0) :
    g.a=0 ∧ g.b=0 ∧ g.e=0 ∧ g.f=0 ∧ h=z := by
  rw [lowCost] at hl
  cases h
  simp [allowed,z] at *
  omega

theorem select (g : Routes) (h : V) (ha : allowed g h)
    (hl : change g h LL=z) (hh : change g h HL=z) :
    g=joint ∧ h=z := by
  have hn := noSingle g h ha (by rw [hl]; rfl)
  rw [hn.2.2.2.2] at hh ⊢
  cases g
  simp [change,lap,HL,z,sub,old,joint] at hh hn ⊢
  omega

-- Exact rank-one correction on arbitrary amplitudes. The vector HH
-- has squared length four, so the coefficient -2 gives eigenvalue -8.
theorem projector (x : V) :
    change joint z x = scale (-2*dot HH x) HH := by
  simp [change,sub,lap,joint,old,z,dot,scale,HH]; omega

theorem compatibility :
    change joint z LL=z ∧ change joint z HL=z ∧ change joint z LH=z ∧
    change joint z HH=scale (-8) HH := by decide

theorem forced (g : Routes) (h : V) (ha : allowed g h)
    (hl : change g h LL=z) (hh : change g h HL=z) :
    change g h HH=scale (-8) HH ∧ change g h HH≠z := by
  obtain ⟨hg,hh'⟩ := select g h ha hl hh
  rw [hg,hh']
  decide

-- With equal payload-sector amplitudes, the old single-turn graph
-- transmits all four signs with their old eigenvalues.
theorem noPayload :
    lap old z LL LL=z ∧ lap old z HL HL=scale 4 HL ∧
    lap old z LH LH=scale 4 LH ∧ lap old z HH HH=scale 8 HH := by decide
end Contact

section Resonance
-- A=1+U R and d=U D. The elastic parity channel solves
-- (A-i d)(x+i y)=A+i d with d nonzero on an open regular shell.
variable {K : Type} [Field K] [IsCharP K 0]
theorem phaseParts (A d x y : K) (hr : A*x+d*y=A) (hi : A*y-d*x=d) :
    (A^2+d^2)*x=A^2-d^2 ∧ (A^2+d^2)*y=2*A*d ∧
    (A^2+d^2)*(x^2+y^2)=A^2+d^2 := by grind

theorem distance (A d x y : K) (hr : A*x+d*y=A) (hi : A*y-d*x=d) :
    (A^2+d^2)*((1+x)^2+y^2)=4*A^2 := by grind

theorem sign (A d x y : K) (hd : d≠0)
    (hr : A*x+d*y=A) (hi : A*y-d*x=d) :
    (x= -1 ∧ y=0) ↔ A=0 := by grind

-- First-order coefficient equations from the same complex equation.
-- At a sign resonance the uncontrolled derivative of D cancels exactly.
theorem turning (U d R Rk dk x y xk yk : K)
    (hu : U≠0) (hd : d≠0) (res : 1+U*R=0)
    (hr : (1+U*R)*x+d*y=1+U*R) (hi : (1+U*R)*y-d*x=d)
    (dr : U*Rk*x+(1+U*R)*xk+dk*y+d*yk=U*Rk)
    (di : U*Rk*y+(1+U*R)*yk-dk*x-d*xk=dk) :
    x= -1 ∧ y=0 ∧ xk=0 ∧ d*yk=2*U*Rk ∧ (yk=0 ↔ Rk=0) := by
  have h := (sign _ _ _ _ hd hr hi).mpr res
  grind

-- Second-order coefficients are normalized Taylor coefficients.
-- At a stationary resonance, the phase error is second order and
-- the in-phase amplitude defect starts beyond second order.
theorem second (U d R2 x2 y2 : K) (hd : d≠0)
    (dr : -(U*R2)+d*y2=U*R2) (di : d*x2=0) :
    x2=0 ∧ d*y2=2*U*R2 := by grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
omit [IsCharP K 0] in
theorem positiveWidth (A U D : K) (hu : 0<U) (hd : 0<D) :
    0<A^2+(U*D)^2 := by
  have hh := OrderedRing.mul_pos hu hd
  have hp := OrderedRing.sq_pos (a:=U*D) (by grind)
  have ha := OrderedRing.sq_nonneg (a:=A)
  grind

theorem signError (U R D x y : K) (hu : 0<U) (hd : 0<D)
    (hr : (1+U*R)*x+U*D*y=1+U*R) (hi : (1+U*R)*y-U*D*x=U*D) :
    x^2+y^2=1 ∧
    (1+x)^2+y^2=4*(1+U*R)^2/((1+U*R)^2+(U*D)^2) ∧
    ((x= -1 ∧ y=0) ↔ 1+U*R=0) := by
  have hp := positiveWidth (1+U*R) U D hu hd
  have hn : (1+U*R)^2+(U*D)^2≠0 := by grind
  have hm := phaseParts _ _ _ _ hr hi
  have he := distance _ _ _ _ hr hi
  have hf := Field.div_mul_cancel (x:=4*(1+U*R)^2) hn
  have hw := OrderedRing.mul_pos hu hd
  refine ⟨?_,?_,sign _ _ _ _ (by grind) hr hi⟩
  · grind
  · grind
-- The squared chord error factors out four powers of the relative
-- detuning whenever A has a double zero. For a unit elastic eigenphase
-- the controlled-sign overlap penalty is 3/16 of this squared chord.
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem quartic (x y A d h B : K) (hr : A*x+d*y=A) (hi : A*y-d*x=d)
    (hd : A=h^2*B) :
    (A^2+d^2)*((1+x)^2+y^2)=4*h^4*B^2 := by
  rw [distance A d x y hr hi, hd]
  grind

omit [IsCharP K 0] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem controlled (x y F : K) (hu : x^2+y^2=1)
    (hf : 16*F=(3-x)^2+y^2) :
    16*(1-F)=3*((1+x)^2+y^2) := by grind
end Resonance

namespace Port
-- For a connector without intermediate vertices, expand the outgoing
-- equations in z on the uniform column. Let b,c list the forward and
-- backward degrees of the terminal vertices. If r is the lead width,
-- the first two reflection moments are sum c = r m and
-- sum (b-r)^2 + sum c^2 = m r^2. No degree cap is needed.
def total : List Int → Int
  | [] => 0
  | x::xs => x+total xs
def dev (r : Int) : List Int → Int
  | [] => 0
  | x::xs => (x-r)^2+dev r xs

theorem expansion (r : Int) (X : List Int) :
    dev r X = dev 0 X-2*r*total X+(X.length:Int)*r^2 := by
  induction X with
  | nil => simp [dev,total]
  | cons x xs ih =>
    simp only [dev,total,List.length_cons,Int.natCast_add,Int.natCast_one]
    grind

theorem positive (r : Int) (X : List Int) : 0≤dev r X := by
  induction X with
  | nil => simp [dev]
  | cons x xs ih =>
    have h := OrderedRing.sq_nonneg (a:=x-r)
    rw [dev]
    omega

theorem allEqual (r : Int) (X : List Int) (h : dev r X=0) :
    ∀ x∈X, x=r := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    have hx := OrderedRing.sq_nonneg (a:=x-r)
    have hy := positive r xs
    rw [dev] at h
    have hh : (x-r)^2=0 := by omega
    have hi : x=r := by
      by_cases hxr : x=r
      · exact hxr
      · have hp := OrderedRing.sq_pos (a:=x-r) (by omega)
        omega
    have ht : dev r xs=0 := by omega
    simp [hi]
    exact ih ht

theorem matchLead (r : Int) (b c : List Int)
    (h1 : total c=(c.length:Int)*r)
    (h2 : dev r b + dev 0 c=(c.length:Int)*r^2) :
    (∀ x∈b, x=r) ∧ (∀ y∈c, y=r) := by
  have ht := expansion r c
  have hz : dev r b + dev r c=0 := by grind
  have hp := positive r b
  have hq := positive r c
  exact ⟨allEqual r b (by omega),allEqual r c (by omega)⟩

-- The volume estimate uses the orthogonal response columns. In units
-- scaled by sqrt(m), the summed column has norm squared m l and total
-- m l. Its squared deviation from the constant vector is m+h-m l.
theorem budget (m h l : Int) (defect : Int)
    (hp : 0≤defect) (hs : defect=m*l-2*(l*m)+(m+h)) :
    m*(l-1)≤h ∧ (m*(l-1)=h ↔ defect=0) := by
  have hd : defect=h-m*(l-1) := by grind
  omega

theorem direct (m h l : Int) (hm : 0<m) (hl : 1≤l)
    (cap : h<m) (hb : m*(l-1)≤h) : l=1 := by
  by_cases hc : 2≤l
  · have ht := Int.mul_nonneg (show 0≤m by omega) (show 0≤l-2 by omega)
    have he : m*(l-2)=m*(l-1)-m := by grind
    omega
  · omega

-- Free carrier at a direct permutation seam. Folding onto equal
-- endpoint amplitudes gives r(I-P) on the joint reversal mode.
theorem fold (r u v : Int) :
    r*(u-v)+r*(v-u)=0 ∧ r*(u-(-u))=2*r*u := by grind
end Port

namespace Elimination
-- Finite resolvent derivative identity. A=E-F on the hidden block,
-- A y=b and A y'= -y. Symmetry gives <b,y'>= -<y,y>.
-- This avoids any assumption of a particular dimension.
theorem derivative {V K : Type} [CommRing K] (ip : V → V → K)
    (A neg : V → V) (selfAdjoint : ∀ u v, ip (A u) v=ip u (A v))
    (minus : ∀ u v, ip u (neg v)= -ip u v)
    (b y dy : V) (h : A y=b) (hd : A dy=neg y) :
    ip b dy= -ip y y := by rw [←h,selfAdjoint,hd,minus]

theorem hiddenZero {V K : Type} [CommRing K] (ip : V → V → K)
    (A neg : V → V) (zero : V)
    (selfAdjoint : ∀ u v, ip (A u) v=ip u (A v))
    (minus : ∀ u v, ip u (neg v)= -ip u v)
    (definite : ∀ u, ip u u=0 → u=zero) (az : A zero=zero)
    (b y dy : V) (h : A y=b) (hd : A dy=neg y) (silent : ip b dy=0) :
    y=zero ∧ b=zero := by
  have ht := derivative ip A neg selfAdjoint minus b y dy h hd
  have hy := definite y (by grind)
  exact ⟨hy,by rw [←h,hy,az]⟩
-- A finite high-frequency coefficient with no cancellable signs.
-- For a real component list v the coefficient is the sum of v_i^2.
-- Complex entries can be represented by their two real coordinates.
section Moment
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K]
def moment : List K → K
  | [] => 0
  | x::xs => x^2+moment xs
theorem nonnegative (v : List K) : 0≤moment v := by
  induction v with
  | nil => rw [moment]; exact Std.le_refl _
  | cons a t ih =>
    have h := OrderedRing.sq_nonneg (a:=a)
    rw [moment]
    grind

theorem invisible (v : List K) (h : moment v=0) : ∀ a∈v, a=0 := by
  induction v with
  | nil => simp
  | cons a t ih =>
    have hu := nonnegative t
    have hv : a≠0 → 0<a^2 := fun z => OrderedRing.sq_pos z
    rw [moment] at h
    have ha : a=0 := by grind
    have ht : moment t=0 := by grind
    simp [ha]
    exact ih ht
end Moment
end Elimination
end OneClock
#print axioms OneClock.energyLadder
#print axioms OneClock.unequalWeights
#print axioms OneClock.unequalRatio
#print axioms OneClock.fixedPhase
#print axioms OneClock.factor
#print axioms OneClock.realParts
#print axioms OneClock.squareZero
#print axioms OneClock.contrast
#print axioms OneClock.balanced
#print axioms OneClock.fluxTrap
#print axioms OneClock.noDeflection
#print axioms OneClock.passive
#print axioms OneClock.stable
#print axioms OneClock.Contact.lowCost
#print axioms OneClock.Contact.noSingle
#print axioms OneClock.Contact.select
#print axioms OneClock.Contact.projector
#print axioms OneClock.Contact.compatibility
#print axioms OneClock.Contact.forced
#print axioms OneClock.Contact.noPayload
#print axioms OneClock.phaseParts
#print axioms OneClock.distance
#print axioms OneClock.sign
#print axioms OneClock.turning
#print axioms OneClock.second
#print axioms OneClock.positiveWidth
#print axioms OneClock.signError
#print axioms OneClock.quartic
#print axioms OneClock.controlled
#print axioms OneClock.Port.expansion
#print axioms OneClock.Port.positive
#print axioms OneClock.Port.allEqual
#print axioms OneClock.Port.matchLead
#print axioms OneClock.Port.budget
#print axioms OneClock.Port.direct
#print axioms OneClock.Port.fold
#print axioms OneClock.Elimination.derivative
#print axioms OneClock.Elimination.hiddenZero
#print axioms OneClock.Elimination.nonnegative
#print axioms OneClock.Elimination.invisible
