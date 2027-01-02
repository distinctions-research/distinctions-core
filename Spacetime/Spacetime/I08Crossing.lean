module

public import Std

@[expose] public section

/- I08. Algebraic certificates for two crossing clocks.
   Contact coordinates are 00, 01, 10, 11. Columns of the unnormalized
   sign transform are LL, HL, LH, HH. All claims here are finite.
   Positive shell densities and the scattering representation are
   hypotheses. No continuum limit, pole value or quadrature is assumed
   proved by these calculations. -/
set_option maxHeartbeats 1000000
open Lean.Grind Std

namespace Crossing

structure Routes where
  a : Int   -- 00-01
  b : Int   -- 00-10
  c : Int   -- 00-11
  d : Int   -- 01-10
  e : Int   -- 01-11
  f : Int   -- 10-11
deriving DecidableEq

structure V4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def Z : V4 := ⟨0,0,0,0⟩
def LL : V4 := ⟨1,1,1,1⟩
def HL : V4 := ⟨1,1,-1,-1⟩
def LH : V4 := ⟨1,-1,1,-1⟩
def HH : V4 := ⟨1,-1,-1,1⟩
def scale (k : Int) (x : V4) : V4 := ⟨k*x.a,k*x.b,k*x.c,k*x.d⟩
def sub (x y : V4) : V4 := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def dot (x y : V4) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
def signs (x : V4) : V4 := ⟨dot LL x,dot HL x,dot LH x,dot HH x⟩
def lap (g : Routes) (x : V4) : V4 :=
  ⟨g.a*(x.a-x.b)+g.b*(x.a-x.c)+g.c*(x.a-x.d),
   g.a*(x.b-x.a)+g.d*(x.b-x.c)+g.e*(x.b-x.d),
   g.b*(x.c-x.a)+g.d*(x.c-x.b)+g.f*(x.c-x.d),
   g.c*(x.d-x.a)+g.e*(x.d-x.b)+g.f*(x.d-x.c)⟩
def prior : Routes := ⟨2,2,0,0,2,2⟩
def V (g : Routes) (x : V4) := sub (lap g x) (lap prior x)
def family (m : Int) : Routes := ⟨2-m,2-m,m,m,2-m,2-m⟩
def passes (g : Routes) : Prop := V g HL = Z ∧ V g LH = Z

theorem signsInverse (x : V4) : signs (signs x) = scale 4 x := by
  simp [signs,LL,HL,LH,HH,dot,scale]; omega

theorem energy (g : Routes) (x : V4) :
    dot x (lap g x) =
      g.a*(x.a-x.b)^2+g.b*(x.a-x.c)^2+g.c*(x.a-x.d)^2+
      g.d*(x.b-x.c)^2+g.e*(x.b-x.d)^2+g.f*(x.c-x.d)^2 := by
  unfold dot lap; grind

theorem uniformFixed (g : Routes) : V g LL = Z := by simp [V,lap,prior,LL,sub,Z]
theorem noUniformOutput (g : Routes) (x : V4) : dot LL (V g x)=0 := by
  unfold dot LL V sub lap prior; grind

-- No a priori square symmetry, equal route counts or sign restriction.
theorem inverse (g : Routes) : passes g ↔ g = family g.c := by
  cases g
  simp [passes,V,sub,lap,HL,LH,Z,prior,family]
  omega

theorem counts (g : Routes) (h : passes g) :
    g.c=g.d ∧ g.a=2-g.c ∧ g.b=2-g.c ∧ g.e=2-g.c ∧ g.f=2-g.c := by
  have := (inverse g).mp h
  cases g
  simp [family] at *
  omega

theorem rankOne (m : Int) (x : V4) :
    V (family m) x = scale (-m*dot HH x) HH := by
  simp [V,lap,prior,family,sub,scale,dot,HH]; grind

theorem remainingAction (g : Routes) (h : passes g) :
    V g HH = scale (-4*g.c) HH := by
  have he := (inverse g).mp h
  calc
    V g HH = V (family g.c) HH := congrArg (fun r => V r HH) he
    _ = scale (-4*g.c) HH := by rw [rankOne]; simp [dot,HH,scale]; omega

def bounded (g : Routes) : Prop :=
  (0≤g.a ∧ g.a≤2) ∧ (0≤g.b ∧ g.b≤2) ∧ (0≤g.c ∧ g.c≤2) ∧
  (0≤g.d ∧ g.d≤2) ∧ (0≤g.e ∧ g.e≤2) ∧ (0≤g.f ∧ g.f≤2)
theorem three (g : Routes) (hb : bounded g) :
    passes g ↔ g=family 0 ∨ g=family 1 ∨ g=family 2 := by
  rw [inverse]
  cases g
  simp [bounded,family] at *
  omega

-- Six independent ternary digits give a bijection with Fin 729.
def index (g : Routes) := g.a+3*g.b+9*g.c+27*g.d+81*g.e+243*g.f
def digits (n : Int) : Routes :=
  ⟨n%3,(n/3)%3,(n/9)%3,(n/27)%3,(n/81)%3,(n/243)%3⟩
theorem rangeIndex (g : Routes) (h : bounded g) : 0≤index g ∧ index g<729 := by
  unfold bounded at h; unfold index; omega
theorem recover (g : Routes) (h : bounded g) : digits (index g) = g := by
  cases g; simp [bounded,digits,index] at *; omega
theorem enumerate (n : Int) (h : 0≤n ∧ n<729) :
    bounded (digits n) ∧ index (digits n)=n := by
  simp [bounded,digits,index]; omega
theorem survivingIndices (g : Routes) (h : bounded g) :
    passes g ↔ index g=656 ∨ index g=364 ∨ index g=72 := by
  have h' := recover g h
  rw [three g h]
  constructor
  · intro yes
    rcases yes with rfl|rfl|rfl <;> decide
  · intro yes
    rw [←h']
    rcases yes with h|h|h <;> rw [h] <;> decide

-- The nonuniform 3 by 3 block in the orthonormal sign basis.
-- a,b,c are diagonal entries. d,e,f are the 12,13,23 entries.
structure Sym (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

def block (g : Routes) : Sym Int :=
  ⟨g.b+g.c+g.d+g.e-4, g.a+g.c+g.d+g.f-4, g.a+g.b+g.e+g.f-8,
   g.c-g.d, g.b-g.e, g.a-g.f⟩

theorem signBlock (g : Routes) :
    let B := block g
    signs (V g HL) = scale 4 ⟨0,B.a,B.d,B.e⟩ ∧
    signs (V g LH) = scale 4 ⟨0,B.d,B.b,B.f⟩ ∧
    signs (V g HH) = scale 4 ⟨0,B.e,B.f,B.c⟩ := by
  simp [block,signs,dot,LL,HL,LH,HH,V,sub,scale,lap,prior]
  omega

structure C3 (K : Type) where
  a : K
  x : K
  b : K
  y : K
  c : K
  z : K

section Shell
variable {K : Type} [Field K]
attribute [local instance] Ring.intCast

def matrix (g : Routes) : Sym K :=
  let t := block g
  ⟨t.a,t.b,t.c,t.d,t.e,t.f⟩

def zero : C3 K := ⟨0,0,0,0,0,0⟩
def hL : C3 K := ⟨1,0,0,0,0,0⟩
def lH : C3 K := ⟨0,0,1,0,0,0⟩

def plus (p q : C3 K) : C3 K :=
  ⟨p.a+q.a,p.x+q.x,p.b+q.b,p.y+q.y,p.c+q.c,p.z+q.z⟩

def mul (t : Sym K) (p : C3 K) : C3 K :=
  ⟨t.a*p.a+t.d*p.b+t.e*p.c, t.a*p.x+t.d*p.y+t.e*p.z,
   t.d*p.a+t.b*p.b+t.f*p.c, t.d*p.x+t.b*p.y+t.f*p.z,
   t.e*p.a+t.f*p.b+t.c*p.c, t.e*p.x+t.f*p.y+t.c*p.z⟩

-- G has diagonal r-iD, s-iE, t-iF. The three widths include all exits.
def green (r s t D E F : K) (p : C3 K) : C3 K :=
  ⟨r*p.a+D*p.x,r*p.x-D*p.a,s*p.b+E*p.y,s*p.y-E*p.b,
   t*p.c+F*p.z,t*p.z-F*p.c⟩
def loss (D E F : K) (p : C3 K) :=
  D*(p.a^2+p.x^2)+E*(p.b^2+p.y^2)+F*(p.c^2+p.z^2)
def im (p q : C3 K) :=
  p.a*q.x-p.x*q.a + (p.b*q.y-p.y*q.b) + (p.c*q.z-p.z*q.c)

theorem linear (A : Sym K) (x y : C3 K) :
    mul A (plus x y) = plus (mul A x) (mul A y) := by
  simp [mul,plus]; grind

theorem hermitian (A : Sym K) (x : C3 K) : im x (mul A x)=0 := by
  unfold im mul; grind

-- Finite optical identity for any incident complex three-vector y.
theorem optical (A : Sym K) (r s t D E F : K) (x y : C3 K)
    (h : x=mul A (plus y (green r s t D E F x))) :
    im y x= -loss D E F x := by
  have hi := hermitian A (plus y (green r s t D E F x))
  rw [←h] at hi
  clear h
  unfold im plus green at hi
  unfold im loss
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem weightZero (D E a b : K) (hD : 0<D) (hE : 0<E)
    (ha : 0≤a) (hb : 0≤b) :
    0≤D*a+E*b ∧ (D*a+E*b=0 ↔ a=0 ∧ b=0) := by
  have h1 := OrderedRing.mul_nonneg (Std.le_of_lt hD) ha
  have h2 := OrderedRing.mul_nonneg (Std.le_of_lt hE) hb
  have h3 := OrderedRing.mul_pos_iff (a:=D) (b:=a)
  have h4 := OrderedRing.mul_pos_iff (a:=E) (b:=b)
  grind

theorem lossZero (D E F : K) (hD : 0<D) (hE : 0<E) (hF : 0<F) (x : C3 K) :
    0≤loss D E F x ∧ (loss D E F x=0 ↔ x=zero) := by
  have norm (a b : K) : 0≤a^2+b^2 ∧ (a^2+b^2=0 ↔ a=0 ∧ b=0) := by
    have ha := OrderedRing.sq_nonneg (a:=a)
    have hb := OrderedRing.sq_nonneg (a:=b)
    have h1 : a≠0 → 0<a^2 := fun h => OrderedRing.sq_pos h
    have h2 : b≠0 → 0<b^2 := fun h => OrderedRing.sq_pos h
    grind
  cases x with
  | mk a i b j c k =>
    have ha := norm a i
    have hb := norm b j
    have hc := norm c k
    have hw := weightZero D E _ _ hD hE ha.1 hb.1
    have hz := weightZero 1 F _ _ (by grind) hF hw.1 hc.1
    simp [zero,loss]
    grind

theorem castZero (n : Int) : (n : K)=0 ↔ n=0 := by
  constructor
  · intro h
    have h1 := OrderedRing.le_of_intCast_le_intCast (R:=K) n 0 (by rw [Ring.intCast_zero,h]; exact Std.le_refl _)
    have h2 := OrderedRing.le_of_intCast_le_intCast (R:=K) 0 n (by rw [Ring.intCast_zero,h]; exact Std.le_refl _)
    omega
  · intro h; rw [h,Ring.intCast_zero]

theorem bareColumns (g : Routes) :
    (mul (matrix g : Sym K) hL=zero ∧ mul (matrix g : Sym K) lH=zero) ↔
    passes g := by
  rw [inverse]
  cases g
  simp [mul,matrix,hL,lH,zero,Semiring.mul_zero,Semiring.mul_one,Semiring.add_zero,
    AddCommMonoid.zero_add,castZero,block,family]
  omega

-- No inversion formula is needed. A positive total width in each
-- channel excludes any nonzero solution of the homogeneous equation.
theorem homogeneous (A : Sym K) (r s t D E F : K)
    (hD : 0<D) (hE : 0<E) (hF : 0<F) (x : C3 K)
    (h : x=mul A (green r s t D E F x)) : x=zero := by
  have hz : plus zero (green r s t D E F x) = green r s t D E F x := by
    simp [plus,zero,AddCommMonoid.zero_add]
  have ho := optical A r s t D E F x zero (by rw [hz]; exact h)
  simp [im,zero,Semiring.zero_mul] at ho
  apply (lossZero D E F hD hE hF x).2.mp
  grind

theorem dressedKernel (A : Sym K) (r s t D E F : K)
    (hD : 0<D) (hE : 0<E) (hF : 0<F) (x y : C3 K)
    (h : x=mul A (plus y (green r s t D E F x))) :
    x=zero ↔ mul A y=zero := by
  constructor
  · intro hx
    rw [hx] at h
    have hz : plus y (green r s t D E F zero) = y := by
      simp [plus,zero,green,Semiring.mul_zero,Semiring.add_zero,AddCommGroup.sub_self]
    rw [hz] at h
    exact h.symm
  · intro hy
    rw [linear,hy] at h
    apply homogeneous A r s t D E F hD hE hF x
    simpa [plus,zero,AddCommMonoid.zero_add] using h

-- Joint theorem. A,B,C are the observed double-continuum weights,
-- D,E,F the total widths, i and j the incoming bound weights.
-- x and y satisfy the two dressed column equations.
theorem inverseFromLoss (g : Routes)
    (r s t D E F A B C i j : K)
    (hD : 0<D) (hE : 0<E) (hF : 0<F)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hi : 0<i) (hj : 0<j)
    (x y : C3 K)
    (hx : x=mul (matrix g) (plus hL (green r s t D E F x)))
    (hy : y=mul (matrix g) (plus lH (green r s t D E F y))) :
    i*loss A B C x + j*loss A B C y=0 ↔ g=family g.c := by
  have p := lossZero A B C hA hB hC x
  have q := lossZero A B C hA hB hC y
  rw [(weightZero i j _ _ hi hj p.1 q.1).2,p.2,q.2,
      dressedKernel _ _ _ _ _ _ _ hD hE hF _ _ hx,
      dressedKernel _ _ _ _ _ _ _ hD hE hF _ _ hy,bareColumns,inverse]

-- A single coherent probe suffices if its two real incident directions
-- enter in different quadratures. Real symmetry of the bare block matters.
def probe (w : K) : C3 K := ⟨1,0,0,w,0,0⟩

theorem separate (A : Sym K) (w : K) (hw : w ≠ 0) :
    mul A (probe w)=zero ↔ mul A hL=zero ∧ mul A lH=zero := by
  simp [mul,probe,hL,lH,zero,Semiring.mul_zero,Semiring.mul_one,Semiring.add_zero,
    AddCommMonoid.zero_add]
  grind

theorem oneProbe (g : Routes) (r s t D E F A B C w : K)
    (hD : 0<D) (hE : 0<E) (hF : 0<F)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hw : w ≠ 0)
    (x : C3 K) (hx : x=mul (matrix g) (plus (probe w) (green r s t D E F x))) :
    loss A B C x=0 ↔ g=family g.c := by
  rw [(lossZero A B C hA hB hC x).2,
      dressedKernel _ _ _ _ _ _ _ hD hE hF _ _ hx,separate _ w hw,bareColumns,inverse]
-- End-to-end finite filter. The observed breakup itself, without a
-- separate elastic measurement, selects the three route tables and fixes
-- the action on the unprobed sign vector.
theorem select729 (g : Routes) (hg : bounded g)
    (r s t D E F A B C i j : K)
    (hD : 0<D) (hE : 0<E) (hF : 0<F)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hi : 0<i) (hj : 0<j)
    (x y : C3 K)
    (hx : x=mul (matrix g) (plus hL (green r s t D E F x)))
    (hy : y=mul (matrix g) (plus lH (green r s t D E F y))) :
    i*loss A B C x + j*loss A B C y=0 ↔
    (index g=656 ∨ index g=364 ∨ index g=72) ∧
    V g LL=Z ∧ V g HL=Z ∧ V g LH=Z ∧ V g HH=scale (-4*g.c) HH := by
  rw [inverseFromLoss g r s t D E F A B C i j hD hE hF hA hB hC hi hj x y hx hy,
      ←inverse,←survivingIndices g hg]
  exact ⟨fun h => ⟨h,uniformFixed g,h.1,h.2,remainingAction g h⟩,fun h => h.1⟩
end Shell

-- Exchange of the two bits interchanges 01 and 10. In this symmetry
-- class the symmetric one-high direction only fixes one joint count.
def bosonic (g : Routes) : Prop := g.a=g.b ∧ g.e=g.f
def together : V4 := ⟨2,0,0,-2⟩
def bosonFamily (m n : Int) : Routes := ⟨2-m,2-m,m,n,2-m,2-m⟩
theorem boseClass (g : Routes) :
    bosonic g ∧ V g together=Z ↔ g=bosonFamily g.c g.d := by
  cases g
  simp [bosonic,together,Z,V,sub,lap,prior,bosonFamily]
  omega
theorem boseCount (m n : Int) :
    bounded (bosonFamily m n) ↔ (0≤m ∧ m≤2) ∧ (0≤n ∧ n≤2) := by
  simp [bounded,bosonFamily]; omega
theorem boseAction (m n : Int) :
    V (bosonFamily m n) HH=scale (-4*m) HH := by
  simp [V,bosonFamily,HH,sub,lap,prior,scale]; omega

section Flux
-- The surviving HH interaction has U=4m. Use A=1+U Re G, d=UD
-- and b=UB, with D the bound and B the breakup width.
-- Reflection x+i y solves (A-i(d+b))(x+i y)=i d.
variable {K : Type} [Field K]
def denom (A d b : K) := A^2+(d+b)^2

theorem amplitudes (A d b x y : K)
    (hr : A*x+(d+b)*y=0) (hi : A*y-(d+b)*x=d) :
    denom A d b*x= -d*(d+b) ∧ denom A d b*y=A*d ∧
    denom A d b*(x^2+y^2)=d^2 ∧
    denom A d b*((1+x)^2+y^2)=A^2+b^2 ∧
    denom A d b*((1+2*x)^2+(2*y)^2)=A^2+(d-b)^2 := by
  unfold denom; grind

theorem flux (A d b x y f : K) (h : denom A d b ≠ 0)
    (hr : A*x+(d+b)*y=0) (hi : A*y-(d+b)*x=d)
    (hf : denom A d b*f=2*d*b) :
    ((1+x)^2+y^2)+(x^2+y^2)+f=1 ∧
    ((1+2*x)^2+(2*y)^2)+2*f=1 := by
  have hm := amplitudes A d b x y hr hi
  clear hr hi
  unfold denom at *
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem regular (A d b : K) (hd : 0<d) (hb : 0≤b) : 0<denom A d b := by
  have h1 := OrderedRing.sq_nonneg (a:=A)
  have h2 := OrderedRing.sq_pos (a:=d+b) (by grind)
  unfold denom; grind

-- Sharp one-sided breakup bound, and its exact saturation conditions.
theorem half (A d b f : K) (hd : 0<d) (hb : 0≤b)
    (hf : denom A d b*f=2*d*b) :
    0≤f ∧ 2*f≤1 ∧ (f=0 ↔ b=0) ∧ (2*f=1 ↔ A=0 ∧ d=b) := by
  have hq := regular A d b hd hb
  have h1 := OrderedRing.sq_nonneg (a:=A)
  have h2 := OrderedRing.sq_nonneg (a:=d-b)
  have h3 : A≠0 → 0<A^2 := fun h => OrderedRing.sq_pos h
  have h4 : d-b≠0 → 0<(d-b)^2 := fun h => OrderedRing.sq_pos h
  have ht : denom A d b*(1-2*f)=A^2+(d-b)^2 := by unfold denom at *; grind
  have h5 := OrderedRing.mul_nonneg_iff (a:=denom A d b) (b:=1-2*f)
  have h6 := OrderedRing.mul_nonneg_iff (a:=denom A d b) (b:=f)
  have h7 := OrderedRing.mul_nonneg (Std.le_of_lt hd) hb
  have h8 : 2*d*b=2*(d*b) := by grind
  have h9 := OrderedRing.mul_pos_iff (a:=d) (b:=b)
  have h10 := OrderedRing.mul_pos_iff (a:=denom A d b) (b:=1-2*f)
  have h11 := OrderedRing.mul_pos_iff (a:=denom A d b) (b:=f)
  grind
end Flux

section Packets
variable {K : Type} [Field K] [IsCharP K 0]

-- On an elastic shell the even eigenphase x+i y obeys
-- (A-i d)(x+i y)=A+i d. Two different ratios cannot give the same phase.
theorem phaseTest (A B d e x y : K)
    (h1 : A*x+d*y=A) (h2 : A*y-d*x=d)
    (k1 : B*x+e*y=B) (k2 : B*y-e*x=e) :
    A*e=B*d := by
  have u : (A*e-B*d)*(x-1)=0 := by grind
  have v : (A*e-B*d)*(x+1)=0 := by grind
  grind

theorem distinguish (U V R D : K) (hu : U≠V) (hd : D≠0) :
    (1+U*R)*(V*D) ≠ (1+V*R)*(U*D) := by grind

-- The deficit in squared modulus of a two-component phase average.
theorem phaseAverage (p x y a b : K)
    (h : x^2+y^2=1) (k : a^2+b^2=1) :
    1-((p*x+(1-p)*a)^2+(p*y+(1-p)*b)^2) =
    p*(1-p)*((x-a)^2+(y-b)^2) := by grind

-- Three unchanged branches and one elastic branch with real overlap x.
-- The even and one-sided controlled-sign fidelities coincide with the
-- formulas in packets.py. The success ceiling is for this fixed target.
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem signFidelity (x t even side : K) (hx : -1≤x)
    (ht : 2*t=1+x) (he : 16*even=10-6*x) (hs : 16*side=10-6*t) :
    even≤1 ∧ 8*side≤5 ∧ (even=1 ↔ x= -1) ∧ (8*side=5 ↔ x= -1) := by grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem perfectEven (A d x y : K)
    (h : x^2+y^2=1) (h1 : A*x+d*y=A) (hd : d≠0)
    (h2 : A*y-d*x=d) : x= -1 ↔ A=0 := by grind
end Packets

section ProbeShell
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

-- Test energy E=12-8 sqrt(7)/3. The two mixed channels have L=sqrt(7).
-- HH has L=h=sqrt(7)+1/2. Both are strictly inside the two-bound
-- angular interval. At q=0 both continua contain E/2 in their interior.
theorem shell (l h E : K) (hl : 0<l) (hl2 : l*l=7) (hh : 2*h=2*l+1)
    (he : 3*E=36-8*l) :
    2<l ∧ l<h ∧ h*h<13 ∧ 4<E ∧ 10*E<63 ∧ 3*E=40-8*h := by
  have h1 := OrderedRing.mul_pos_iff (a:=l-2) (b:=l+2)
  have h2 := OrderedRing.mul_pos_iff (a:=3-l) (b:=3+l)
  have h3 : (l-2)*(l+2)=3 := by grind
  have h4 : (3-l)*(3+l)=2 := by grind
  have h5 : 4*(h*h)=29+4*l := by grind
  have h6 := OrderedRing.mul_pos_iff (a:=2*l-5) (b:=2*l+5)
  have h7 : (2*l-5)*(2*l+5)=3 := by grind
  grind

-- Two sign choices have nonzero lower residues throughout that interval.
theorem lowerWeights (l p m : K) (hl : 2<l)
    (hp : 3*l*p=l-2) (hm : 3*l*m=l+2) :
    0<p ∧ 0<m ∧ 0<p*m := by
  have h1 := OrderedRing.mul_pos_iff (a:=3*l) (b:=p)
  have h2 := OrderedRing.mul_pos_iff (a:=3*l) (b:=m)
  have h3 := OrderedRing.mul_pos_iff (a:=p) (b:=m)
  grind
end ProbeShell

namespace Capacity
-- A particle chooses two different route labels. Every pair of
-- particles below shares exactly one route, with no bound on the size
-- of the ambient sets. If the common route of two particles is absent
-- at a third, the three particles already exhaust the family.
variable {I R : Type} (onRoute : I → R → Prop)
def AtMostTwo : Prop :=
  ∀ i a b c, onRoute i a → onRoute i b → onRoute i c → a≠b → c=a ∨ c=b
def Meet : Prop :=
  ∀ i j, i≠j → ∃ a, onRoute i a ∧ onRoute j a ∧
    ∀ b, onRoute i b → onRoute j b → b=a

theorem triangle (two : AtMostTwo onRoute) (meet : Meet onRoute)
    (i j k : I) (p : R) (hij : i≠j)
    (ip : onRoute i p) (jp : onRoute j p) (kp : ¬onRoute k p) :
    ∀ m, m=i ∨ m=j ∨ m=k := by
  obtain ⟨t,_,_,hu⟩ := meet i j hij
  have ht := hu p ip jp
  obtain ⟨q,iq,kq,_⟩ := meet i k (by grind)
  obtain ⟨r,jr,kr,_⟩ := meet j k (by grind)
  have hpq : p≠q := by grind
  have hpr : p≠r := by grind
  have hqr : q≠r := by grind
  intro m
  by_cases hmi : m=i
  · exact Or.inl hmi
  by_cases hmj : m=j
  · exact Or.inr (Or.inl hmj)
  by_cases hmk : m=k
  · exact Or.inr (Or.inr hmk)
  obtain ⟨a,ia,ma,ua⟩ := meet i m (by grind)
  obtain ⟨b,jb,mb,ub⟩ := meet j m (by grind)
  obtain ⟨c,kc,mc,uc⟩ := meet k m (by grind)
  have h1 := two i p q a ip iq ia hpq
  have h2 := two j p r b jp jr jb hpr
  have h3 := two k q r c kq kr kc hqr
  grind

theorem star (two : AtMostTwo onRoute) (meet : Meet onRoute)
    (four : ∀ i j k : I, ∃ m, m≠i ∧ m≠j ∧ m≠k)
    (i j : I) (hij : i≠j) : ∃ p, ∀ m, onRoute m p := by
  obtain ⟨p,ip,jp,_⟩ := meet i j hij
  refine ⟨p,?_⟩
  intro k
  by_cases kp : onRoute k p
  · exact kp
  obtain ⟨m,mi,mj,mk⟩ := four i j k
  have := triangle onRoute two meet i j k p hij ip jp kp m
  grind

-- In a common core of m shared routes with 2-m private routes per
-- particle, t high bits give this sign-sector energy. Its connected
-- coefficients are forward finite differences at zero.
def energyAt (m : Int) (t : Nat) : Int := 2*((2-m)*(t:Int)+m*((t%2:Nat):Int))
def phase (t : Nat) : Int := 1-2*((t%2:Nat):Int)
def diff (m : Int) : Nat → Nat → Int
  | 0,t => energyAt m t
  | n+1,t => diff m n (t+1) - diff m n t

theorem alternate (t : Nat) : phase (t+1)= -phase t := by
  unfold phase; omega
theorem first (m : Int) (t : Nat) :
    diff m 1 t = 2*(2-m)+2*m*phase t := by
  have h : (((t+1)%2:Nat):Int)=1-((t%2:Nat):Int) := by omega
  have h' : ((t+1:Nat):Int)=(t:Int)+1 := by omega
  rw [diff,diff,diff]
  unfold energyAt phase
  rw [h,h']
  grind
theorem connected (m : Int) (n t : Nat) :
    diff m (n+2) t = 2*m*(-2:Int)^(n+1)*phase t := by
  induction n generalizing t with
  | zero =>
    rw [diff,first,first,alternate]
    grind
  | succ n ih =>
    rw [diff,ih,ih,alternate,Int.pow_succ (-2) (n+1)]
    grind
theorem contactMany (m : Int) :
    diff m 2 0= -4*m ∧ diff m 3 0=8*m ∧ diff m 4 0= -16*m := by
  rw [connected m 0,connected m 1,connected m 2]
  unfold phase
  simp; omega
end Capacity

namespace Held
-- Independent two-held-source scalar calculation. w = eta*q^(D-1).
-- Clearing the determinant of the two remaining contact equations
-- gives the secular polynomial. This does not assert decay or root count.
theorem determinant {K : Type} [CommRing K] (q w : K) :
    ((1-3*q^2)^2-q^2)*(1+w)-4*w*(1-3*q^2)*(1-q^2) =
    1-7*q^2+9*q^4-w*(3-9*q^2+3*q^4) := by grind

-- The two contact equations themselves imply that polynomial.
theorem secular {K : Type} [CommRing K] (q w g : K)
    (ho : q*g=1-3*q^2)
    (hi : (1+w)*(g*g-1)*q=4*w*g*(1-q^2)) :
    1-7*q^2+9*q^4-w*(3-9*q^2+3*q^4)=0 := by
  rw [←determinant]
  grind

-- c,s and a,b are cosine,sine of the two independent orbital
-- tunneling angles. The two coherent inputs split into sum and
-- difference angles. At full transfer of the second orbital,
-- the product input loses exactly the first cosine squared.
theorem assignment {K : Type} [CommRing K] (c s a b : K)
    (h : c^2+s^2=1) (k : a^2+b^2=1) :
    (c*a+s*b)^2+(c*b-s*a)^2=1 ∧
    (c*a-s*b)^2+(c*b+s*a)^2=1 ∧
    (a=0 → (c*b)^2+(s*a)^2=c^2) := by grind
end Held
end Crossing
#print axioms Crossing.signsInverse
#print axioms Crossing.energy
#print axioms Crossing.uniformFixed
#print axioms Crossing.noUniformOutput
#print axioms Crossing.inverse
#print axioms Crossing.counts
#print axioms Crossing.rankOne
#print axioms Crossing.remainingAction
#print axioms Crossing.three
#print axioms Crossing.rangeIndex
#print axioms Crossing.recover
#print axioms Crossing.enumerate
#print axioms Crossing.survivingIndices
#print axioms Crossing.signBlock
#print axioms Crossing.linear
#print axioms Crossing.hermitian
#print axioms Crossing.optical
#print axioms Crossing.weightZero
#print axioms Crossing.lossZero
#print axioms Crossing.castZero
#print axioms Crossing.bareColumns
#print axioms Crossing.homogeneous
#print axioms Crossing.dressedKernel
#print axioms Crossing.inverseFromLoss
#print axioms Crossing.separate
#print axioms Crossing.oneProbe
#print axioms Crossing.select729
#print axioms Crossing.boseClass
#print axioms Crossing.boseCount
#print axioms Crossing.boseAction
#print axioms Crossing.amplitudes
#print axioms Crossing.flux
#print axioms Crossing.regular
#print axioms Crossing.half
#print axioms Crossing.phaseTest
#print axioms Crossing.distinguish
#print axioms Crossing.phaseAverage
#print axioms Crossing.signFidelity
#print axioms Crossing.perfectEven
#print axioms Crossing.shell
#print axioms Crossing.lowerWeights
#print axioms Crossing.Capacity.triangle
#print axioms Crossing.Capacity.star
#print axioms Crossing.Capacity.alternate
#print axioms Crossing.Capacity.first
#print axioms Crossing.Capacity.connected
#print axioms Crossing.Capacity.contactMany
#print axioms Crossing.Held.determinant
#print axioms Crossing.Held.secular
#print axioms Crossing.Held.assignment
