module

public import Std

@[expose] public section

/- I07. Finite certificates for the scalar exchange clock.
   z = E - 6, a = relative hopping, s = sigma, r = signed root epsilon L,
   t = tail self-energy, q = tail ratio, p = n² = total contact probability.
   All identities are algebraic. The analytic limit and scattering claims
   are outside this file. -/
set_option maxHeartbeats 1000000
open Lean.Grind Std
namespace FieldClock

-- Binary route counts. These are the actual diagonal shifts from 6 in
-- the m-positive, f-negative sector, including the free f contribution.
def shifts (l r c : Int) :=
  (2*l+c-6, 2*r+c-6, 2*l-4, 2*r-4)
theorem routeCounts (l r c : Int) :
    shifts l r c = (0,0,0,0) ↔ l = 2 ∧ r = 2 ∧ c = 2 := by
  simp [shifts]; omega

section Algebra
variable {K : Type} [CommRing K]

-- Folding the crossing on a parity eigenvector (x, -s*x).
theorem crossing (s x : K) (hs : s*s = 1) :
    -2*(-s*x) = 2*s*x ∧ -2*x = 2*s*(-s*x) := by grind

theorem determine (a s t z : K) (hc : z = 2*s+4*t) :
    t*(z-t) = a*a ↔ 3*t*t+2*s*t = a*a := by grind

theorem completeSquare (a s t : K) (hs : s*s = 1)
    (ht : 3*t*t+2*s*t = a*a) :
    (3*t+s)*(3*t+s) = 1+3*a*a := by grind

theorem rigid (tp tm zp zm r : K)
    (hp : 3*tp+1 = r) (hm : 3*tm-1 = r)
    (h1 : zp = 2+4*tp) (h2 : zm = -2+4*tm) :
    3*zp = 4*r+2 ∧ 3*zm = 4*r-2 ∧ 3*(zp-zm) = 4 := by grind

-- The same total recoil energy k added to both modes preserves the gap.
theorem recoil (zp zm k : K) (h : 3*(zp-zm) = 4) :
    3*((6+zp+k)-(6+zm+k)) = 4 := by grind

-- The half-line amplitudes are x at 0 and 2*x*q^j at j > 0.
theorem contact (a s t z q x : K) (hc : z = 2*s+4*t) (hq : t = -a*q) :
    2*s*x-2*a*(2*x*q) = z*x := by grind

theorem firstLayer (a z q x : K) (h : z*q = -a*(1+q*q)) :
    -2*a*x-a*(2*x*q*q) = z*(2*x*q) := by grind

theorem tail (a z q x : K) (h : z*q = -a*(1+q*q)) (j : Nat) :
    -a*(2*x*q^j)-a*(2*x*q^(j+2)) = z*(2*x*q^(j+1)) := by
  rw [Semiring.pow_succ q (j+1), Semiring.pow_succ q j]
  grind

-- Exact norm through layer N, with y = q² and y^N the uncut power.
def weight (y : K) : Nat → K
  | 0 => 1
  | j+1 => weight y j + 4*y^(j+1)
theorem finiteNorm (y : K) (N : Nat) :
    (1-y)*weight y N = 1+3*y-4*y^(N+1) := by
  induction N with
  | zero => simp [weight,Semiring.pow_one]; grind
  | succ j ih =>
    rw [weight, Semiring.pow_succ y (j+1)]
    grind

theorem remainder (p y : K) (h : p*(1+3*y) = 1-y) (N : Nat) :
    (1-y)*(1-p*weight y N) = 4*p*y^(N+1) := by
  have := finiteNorm y N
  grind

-- Half-sum and half-difference of the amplitudes of the two parities.
-- x is real. y+i*w is the second amplitude, including relative phase.
theorem orderedRead (x y w : K) :
    ((x+y)^2+w^2) + ((x-y)^2+w^2) = 2*(x^2+y^2+w^2) ∧
    ((x+y)^2+w^2) - ((x-y)^2+w^2) = 4*x*y := by grind

-- The asymmetric binary case has a discriminant Q² - 24 c²(s+2).
theorem asymmetric (z l r c s : K) :
    (-3*z+l)*(2*z+r)-c*c*(s+2) =
      -6*z*z+(2*l-3*r)*z+(l*r-c*c*(s+2)) ∧
    (2*l-3*r)^2+24*(l*r-c*c*(s+2)) = (2*l+3*r)^2-24*c*c*(s+2) := by grind

-- Equal arm strengths B, opposite contact eigenvalues ±u.
def poly (B U z : K) := (z-U)*((B-1)*z+U)
theorem translate (B u z D : K) (h : (B-1)*D=(B-2)*u) :
    poly B u (z+D) = poly B (-u) z := by unfold poly; grind
end Algebra

section Root
variable {K : Type} [Field K] [IsCharP K 0]

theorem fromRoot (a s t r : K) (hs : s*s=1) (hr : r*r=1+3*a*a)
    (ht : 3*t+s=r) : 3*t*t+2*s*t=a*a := by grind

theorem recurrence (a t z q : K) (ha : a ≠ 0)
    (h : t*(z-t)=a*a) (hq : t = -a*q) :
    z*q = -a*(1+q*q) := by grind

theorem ratio (a s r q : K) (ha : a ≠ 0) (hs : s*s=1)
    (hr : r*r=1+3*a*a) (hq : 3*(-a*q)+s=r) :
    3*(r+s)*(q*q)=r-s := by grind

theorem normalization (r s y p : K) (hr : r ≠ 0) (hy : 3*(r+s)*y=r-s)
    (hp : 3*r*p=r+2*s) :
    p*(1+3*y)=1-y := by grind

theorem occupations (a r p m : K) (hr : r ≠ 0) (h : r*r=1+3*a*a)
    (hp : 3*r*p=r+2) (hm : 3*r*m=r-2) :
    3*(p+m)=2 ∧ 3*r*(p-m)=4 ∧ 3*(1+3*a*a)*p*m=a*a-1 := by grind

-- Every solution lies on one of the two signed roots.
theorem alternatives (a s t L : K) (hs : s*s=1) (hL : L*L=1+3*a*a)
    (ht : 3*t*t+2*s*t=a*a) :
    3*t+s=L ∨ 3*t+s= -L := by
  have h := completeSquare a s t hs ht
  grind

theorem differentClouds (r y w : K) (hr : r ≠ 0)
    (hy : 3*(r+1)*y=r-1) (hw : 3*(r-1)*w=r+1) :
    y ≠ w := by grind

-- No root with nonzero hopping terminates at finite separation.
theorem neverEnds (a z q : K) (ha : a ≠ 0) (h : z*q = -a*(1+q*q))
    (j : Nat) : q^j ≠ 0 := by
  intro h0
  have := Field.of_pow_eq_zero q j h0
  grind

-- The discriminant of a quadratic in z cannot be the square
-- of a quadratic when its square completion leaves a linear term.
theorem squareObstruction (a b c d e f : K) (ha : a ≠ 0)
    (h4 : a*a = d*d) (h3 : 2*a*b = 2*d*e)
    (h2 : b*b+2*a*c = e*e+2*d*f) :
    2*b*c=2*e*f ∧ c*c=f*f := by
  have h : a=d ∨ a= -d := by grind
  rcases h with h | h <;> grind

-- Two different launch energies already force the trace and gap
-- if both parabolic components with equal arm strength B translate.
theorem traceAndGap (B u v x y D : K)
    (hB : B ≠ 0) (hu : u ≠ v) (hx : x ≠ y)
    (h1 : poly B u (x+D) = poly B v x)
    (h2 : poly B u (y+D) = poly B v y) :
    u+v=0 ∧ (B-1)*D=(B-2)*u := by
  unfold poly at h1 h2
  have hl : 2*(B-1)*D=(B-2)*(u-v) := by grind
  have hc : (B-1)*D*D-(B-2)*u*D = u*u-v*v := by grind
  have h : B*B*(u*u-v*v)=0 := by grind
  grind
end Root

section Physical
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]
theorem threshold (a L : K) (ha : 0 < a) (hl : 0 < L) (h : L*L=1+3*a*a) :
    1 < L ∧ (2 < L ↔ 1 < a) := by
  have h1 := OrderedRing.mul_pos ha ha
  have h2 := OrderedRing.mul_pos_iff (a := L-1) (b := L+1)
  have h3 := OrderedRing.mul_pos_iff (a := L-2) (b := L+2)
  have h4 := OrderedRing.mul_pos_iff (a := a-1) (b := a+1)
  have h5 : (L-2)*(L+2) = 3*((a-1)*(a+1)) := by grind
  have h6 : (L-1)*(L+1) = 3*(a*a) := by grind
  grind

-- y and w are the two squared tail ratios after sorting by epsilon*sigma.
theorem physical (L y w : K) (hl : 1 < L)
    (hy : 3*(L+1)*y=L-1) (hw : 3*(L-1)*w=L+1) :
    0 < y ∧ y < 1 ∧ 0 < w ∧ (w < 1 ↔ 2 < L) := by
  have h1 := OrderedRing.mul_pos_iff (a := L+1) (b := y)
  have h2 := OrderedRing.mul_pos_iff (a := L+1) (b := 1-y)
  have h3 := OrderedRing.mul_pos_iff (a := L-1) (b := w)
  have h4 := OrderedRing.mul_pos_iff (a := L-1) (b := 1-w)
  have h5 : 3*((L+1)*y) = L-1 := by grind
  have h6 : 3*((L+1)*(1-y)) = 2*L+4 := by grind
  have h7 : 3*((L-1)*w) = L+1 := by grind
  have h8 : 3*((L-1)*(1-w)) = 2*L-4 := by grind
  grind
end Physical

section Doublet
variable {K : Type} [Field K] [IsCharP K 0]

structure Mode (a r s z q p : K) : Prop where
  energy : 3*z = 4*r+2*s
  core : z = 2*s-4*a*q
  ray : z*q = -a*(1+q*q)
  decay : 3*(r+s)*(q*q)=r-s
  occupation : 3*r*p=r+2*s
  norm : p*(1+3*(q*q))=1-q*q

theorem existsMode (a r s : K) (ha : a ≠ 0) (hr : r ≠ 0)
    (h : r*r=1+3*a*a) (hs : s*s=1) :
    ∃ z q p, Mode a r s z q p := by
  let t := (r-s)/3
  let q := -t/a
  let p := (r+2*s)/(3*r)
  let z := 2*s+4*t
  have ht : 3*t+s=r := by
    have ht' := Field.div_mul_cancel (x:=r-s) (y:=(3:K)) (by grind)
    unfold t
    grind
  have hq : t= -a*q := by
    have hq' := Field.div_mul_cancel (x:= -t) ha
    unfold q
    grind
  have hp : 3*r*p=r+2*s := by
    have hp' := Field.div_mul_cancel (x:=r+2*s) (y:=3*r) (by grind)
    unfold p
    grind
  have hquad := fromRoot a s t r hs h ht
  have hd := ratio a s r q ha hs h (by grind)
  have htz := (determine a s t z rfl).mpr hquad
  exact ⟨z,q,p, by unfold z; grind, by unfold z; grind,
    recurrence a t z q ha htz hq, hd, hp, normalization r s (q*q) p hr hd hp⟩

-- Link the abstract Mode to the actual recurrence and probability
-- remainder at every finite depth, with contact amplitude set to one.
theorem profile (a r s z q p : K) (ha : a ≠ 0) (M : Mode a r s z q p)
    (j : Nat) :
    2*s-2*a*(2*q)=z ∧ -2*a-a*(2*q*q)=z*(2*q) ∧
    -a*(2*q^j)-a*(2*q^(j+2))=z*(2*q^(j+1)) ∧
    2*q^(j+1) ≠ 0 ∧
    (1-q*q)*(1-p*weight (q*q) j)=4*p*(q*q)^(j+1) := by
  have hc := M.core
  have hl := firstLayer a z q 1 M.ray
  have ht := tail a z q 1 M.ray j
  have hn := neverEnds a z q ha M.ray (j+1)
  exact ⟨by grind, by grind, by grind, by grind, remainder p (q*q) M.norm j⟩

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem exterior (a z q : K) (ha : 0 < a) (h : z*q= -a*(1+q*q))
    (hq : q*q < 1) : 4*a*a < z*z := by
  have he : (z*z-4*a*a)*(q*q) = (a*(1-q*q))*(a*(1-q*q)) := by grind
  have hp := OrderedRing.mul_pos ha (show 0 < 1-q*q by grind)
  have hs := OrderedRing.mul_pos hp hp
  have hh := OrderedRing.mul_pos_iff (a:=z*z-4*a*a) (b:=q*q)
  have h0 := OrderedRing.sq_nonneg (a:=q)
  have h1 : q^2=q*q := by grind
  grind

theorem normalizedWeight (a r s z q p : K) (M : Mode a r s z q p)
    (hq : 0 < q*q ∧ q*q < 1) : 0 < p ∧ p < 1 := by
  have hp := M.norm
  have h1 := OrderedRing.mul_pos_iff (a:=p) (b:=1+3*(q*q))
  have h2 := OrderedRing.mul_pos_iff (a:=1-p) (b:=1+3*(q*q))
  have h3 : (1-p)*(1+3*(q*q))=4*(q*q) := by grind
  grind

-- Joint existence, with only the physical hopping and a signed square
-- root supplied. No contact probabilities or tail ratios are assumed.
theorem doublet (a r : K) (ha : 1 < a) (h : r*r=1+3*a*a) :
    ∃ zp zm qp qm p m,
      Mode a r 1 zp qp p ∧ Mode a r (-1) zm qm m ∧
      3*(zp-zm)=4 ∧ 0 < qp*qp ∧ qp*qp < 1 ∧ 0 < qm*qm ∧ qm*qm < 1 ∧
      qp*qp ≠ qm*qm ∧ 4*a*a < zp*zp ∧ 4*a*a < zm*zm ∧
      3*(p+m)=2 ∧ 3*r*(p-m)=4 ∧ 3*(1+3*a*a)*p*m=a*a-1 := by
  have h0 : 0 < a := by grind
  have h1 := OrderedRing.mul_pos h0 h0
  have hr : r ≠ 0 := by grind
  obtain ⟨zp,qp,p,mp⟩ := existsMode a r 1 (by grind) hr h (by grind)
  obtain ⟨zm,qm,m,mm⟩ := existsMode a r (-1) (by grind) hr h (by grind)
  have ep := mp.energy
  have em := mm.energy
  have dp := mp.decay
  have dm : 3*(r-1)*(qm*qm)=r+1 := by have := mm.decay; grind
  have hm : 3*r*m=r-2 := by have := mm.occupation; grind
  have hd : 0 < qp*qp ∧ qp*qp < 1 ∧ 0 < qm*qm ∧ qm*qm < 1 := by
    by_cases hrp : 0 < r
    · have ⟨hl,ht⟩ := threshold a r h0 hrp h
      have := physical r (qp*qp) (qm*qm) hl dp dm
      grind
    · have ⟨hl,ht⟩ := threshold a (-r) h0 (by grind) (by grind)
      have := physical (-r) (qm*qm) (qp*qp) hl (by grind) (by grind)
      grind
  exact ⟨zp,zm,qp,qm,p,m,mp,mm, by grind, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2,
    differentClouds r _ _ hr dp dm, exterior a zp qp h0 mp.ray hd.2.1,
    exterior a zm qm h0 mm.ray hd.2.2.2, occupations a r p m hr h (by have := mp.occupation; grind) hm⟩
end Doublet

-- Complementary finite obstruction for two ordinary arms, both carrying
-- the actual layer-two degree shift -2. Fold on the central parity.
-- U is the folded contact shift, A = a² and s = z-t. Clearing the
-- layer-two denominator gives 2z+s²=U(s+2).
section Single
variable {K : Type} [CommRing K]
def lin (u z : K) := (u+4)*(u-z)
def con (u z : K) := 2*(z+2)*(z-u)^2
def secular (u z A : K) := A^2 + lin u z*A + con u z

theorem singleEliminate (u z s A : K) (h1 : 2*z+s*s=u*(s+2))
    (h2 : A=s*(z-s)) : secular u z A = 0 := by
  unfold secular lin con; grind

def obstruction (u v D z : K) :=
  let l := lin v (z+D)-lin u z
  let c := con v (z+D)-con u z
  c^2-lin u z*c*l+con u z*l^2

theorem singleShared (u v D z A : K) (hu : secular u z A = 0)
    (hv : secular v (z+D) A = 0) : obstruction u v D z = 0 := by
  unfold obstruction
  unfold secular at hu hv
  grind

-- Fifth and fourth finite differences of the obstruction distinguish
-- all shared samples on an arithmetic progression of length six.
set_option maxRecDepth 4000 in
theorem fifth (u v D x h : K) :
    let f := fun n => obstruction u v D (x+n*h)
    f 5-5*f 4+10*f 3-10*f 2+5*f 1-f 0 = 240*(u-v)^2*h^5 := by
  unfold obstruction lin con; grind

theorem fourth (u D x h : K) :
    let f := fun n => obstruction u u D (x+n*h)
    f 4-4*f 3+6*f 2-4*f 1+f 0 = 864*D^2*h^4 := by
  unfold obstruction lin con; grind
end Single

-- Six equally spaced relative energies already preclude any shift.
-- Their six hopping squares A may differ freely across samples.
theorem singleRigid {K : Type} [Field K] [IsCharP K 0] (u v D x h : K)
    (hh : h ≠ 0)
    (H : ∀ n : K, n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 → ∃ A,
      secular u (x+n*h) A = 0 ∧ secular v ((x+n*h)+D) A = 0) :
    D = 0 := by
  have hz (n : K) (hn : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5) : obstruction u v D (x+n*h) = 0 := by
    obtain ⟨A,h1,h2⟩ := H n hn
    exact singleShared u v D _ A h1 h2
  have h0 := hz 0 (by grind)
  have h1 := hz 1 (by grind)
  have h2 := hz 2 (by grind)
  have h3 := hz 3 (by grind)
  have h4 := hz 4 (by grind)
  have h5 := hz 5 (by grind)
  have hV := fifth u v D x h
  have huv : u=v := by grind
  subst v
  have hU := fourth u D x h
  grind

section Binary
variable {K : Type} [Field K] [IsCharP K 0]

-- In the asymmetric case write the candidate square root as d*s²+e*s+f.
-- The target is (3*s²+b*s+k)² - 24*c²*(s+2). Four leading coefficients
-- already contradict nonzero crossing multiplicity c.
theorem asymmetricNoSquare (b k d e f c : K) (hc : c ≠ 0)
    (h4 : 3*3=d*d) (h3 : 2*3*b=2*d*e) (h2 : b*b+2*3*k=e*e+2*d*f) :
    2*b*k-24*c*c ≠ 2*e*f := by
  have := squareObstruction (3:K) b k d e f (by grind) h4 h3 h2
  grind

-- With both arms doubled and a crossing multiplicity c, the folded
-- contact shifts are 2c-2 and -2. Derive c and the gap from two samples.
theorem doubled (c x y D : K) (hc : c ≠ 0) (hx : x ≠ y)
    (h1 : poly 4 (2*c-2) (x+D) = poly 4 (-2) x)
    (h2 : poly 4 (2*c-2) (y+D) = poly 4 (-2) y) :
    c=2 ∧ 3*D=4 := by
  have := traceAndGap 4 (2*c-2) (-2) x y D (by grind) (by grind) hx h1 h2
  grind

-- Equal coherent superposition. cp and cm are the two contact weights,
-- u and v the real and imaginary components of the unit relative phase.
theorem readClock (a r x y u v cp cm : K)
    (hr : r ≠ 0) (h : r*r=1+3*a*a)
    (hp : 3*r*(x*x)=r+2) (hm : 3*r*(y*y)=r-2)
    (hu : u*u+v*v=1)
    (h1 : 4*cp=(x+y*u)^2+(y*v)^2)
    (h2 : 4*cm=(x-y*u)^2+(y*v)^2) :
    3*(cp+cm)=1 ∧ cp-cm=x*y*u ∧
    3*(1+3*a*a)*(x*y)^2 = a*a-1 := by
  have ⟨hs,_,hd⟩ := occupations a r (x*x) (y*y) hr h hp hm
  clear hp hm hr h
  constructor
  · clear hd; grind
  constructor
  · clear hs hd; grind
  · clear h1 h2 hu hs; grind
end Binary

section Launch
variable {K : Type} [Field K]

-- Two-channel inverse at a nonsingular transfer matrix. Can be applied
-- to either parity or to a 2 by 2 Gram matrix for a wider input space.
theorem inverseLaunch (a b c d u v : K) (h : a*d-b*c ≠ 0) :
    ∃ x y, a*x+b*y=u ∧ c*x+d*y=v := by
  let x := (d*u-b*v)/(a*d-b*c)
  let y := (a*v-c*u)/(a*d-b*c)
  have hx : x*(a*d-b*c)=d*u-b*v := Field.div_mul_cancel h
  have hy : y*(a*d-b*c)=a*v-c*u := Field.div_mul_cancel h
  exact ⟨x,y,by grind,by grind⟩

-- Total unit launch budget, equal formed weights w in both parities,
-- per-sector conversion rates l and r, yield Y. No instantaneous read
-- is being equated to this probability.
theorem formation (l r x y w Y : K)
    (hb : x+y=1) (hl : l*x=w) (hr : r*y=w) (hy : Y=2*w) :
    (l+r)*Y=2*l*r := by grind

-- Rank-one obstruction: with both entries nonzero, targeting a single
-- velocity using the scalar input x is impossible at nonzero yield.
theorem rankOne (a b x : K) (ha : a ≠ 0) (h : a*x=0) : b*x=0 := by grind
end Launch

namespace Visitor
-- Independent visitor control. The three slots below are X,B,Y.
def left {T : Type} (v : T × T × T) := (v.2.1, v.1, v.2.2)
def right {T : Type} (v : T × T × T) := (v.1, v.2.2, v.2.1)
theorem relay {T : Type} (s b d : T) :
    left (s,b,d) = (b,s,d) ∧ right (left (s,b,d)) = (b,d,s) ∧
    left (right (b,d,s)) = (s,b,d) := by exact ⟨rfl,rfl,rfl⟩

-- Two-site antisymmetric slots receive the same energy from I - Swap.
-- The entries of a wedge with the constant vector have form y-x.
theorem swap {K : Type} [CommRing K] (x y : K) :
    (y-x)-(x-y) = 2*(y-x) := by grind

-- The discrete path and its bond difference, on an arbitrary
-- combination of the unnormalized energy-1 and energy-3 vectors.
def path (x y z : Int) := (x-y, 2*y-x-z, z-y)
def hand (x y z : Int) := (x-y, z-x, y-z)
def code (u v : Int) := (u+v,-2*v,-u+v)
theorem pathClock (u v : Int) :
    path (u+v) (-2*v) (-u+v) = code u (3*v) ∧
    hand (u+v) (-2*v) (-u+v) = code (3*v) u := by
  simp [path, hand, code]; omega

-- Sum the four steps out of a coincidence. The formal inverse
-- plane-wave factors ai and bi enter linearly, so no division is needed.
theorem fourSteps {K : Type} [CommRing K] (a ai b bi wl vl wr vr : K)
    (h : wl+vl=wr+vr) :
    (wl*(ai+b)+vl*(bi+a))+(wr*(ai+b)+vr*(bi+a))-
    (wl+vl)*(a+ai+b+bi) = (wr-vl)*((b-bi)-(a-ai)) := by grind

-- Entries of the three sorted sectors, evaluated on their seams.
-- At the first seam the last two monomials coincide. At the second
-- seam the first two coincide. The forbidden matter coincidence kills
-- the first and third sector sums respectively, and the triple is zero.
def first {K : Type} [CommRing K] (x y : K) := x-y
def middle {K : Type} [CommRing K] (t x y z : K) := x-(1+t)*y+t*z
def last {K : Type} [CommRing K] (t y z : K) := -t*y+t*z
theorem seams {K : Type} [CommRing K] (t x y z : K) :
    first x y = middle t x y y ∧ middle t x x z = last t x z ∧
    first x x = 0 ∧ last t y y = 0 ∧ middle t x x x = 0 := by
  unfold first middle last
  grind

-- Matching at the two mixed contacts. w = iD and t=(1+w)/(1-w).
theorem matching {K : Type} [CommRing K] (t w : K)
    (h : (1-w)*t=1+w) :
    (1+t)*(1-w)=2 ∧ (1+t)*(1+w)=2*t := by grind

-- Unit phase from its two component equations. x + i*y = t.
theorem unitPhase {K : Type} [Field K] (x y D : K)
    (hr : x+D*y=1) (hi : y-D*x=D) :
    x*x+y*y=1 := by grind

-- Conditional Bell fidelity arithmetic for the stated matter-only channel.
theorem bell {K : Type} [CommRing K] (P F : K)
    (h : 8*F = 4*P + P + 2*(1-P)) :
    8*F=2+3*P := by grind
end Visitor
end FieldClock
#print axioms FieldClock.routeCounts
#print axioms FieldClock.crossing
#print axioms FieldClock.determine
#print axioms FieldClock.completeSquare
#print axioms FieldClock.rigid
#print axioms FieldClock.recoil
#print axioms FieldClock.contact
#print axioms FieldClock.firstLayer
#print axioms FieldClock.tail
#print axioms FieldClock.finiteNorm
#print axioms FieldClock.remainder
#print axioms FieldClock.orderedRead
#print axioms FieldClock.asymmetric
#print axioms FieldClock.translate
#print axioms FieldClock.fromRoot
#print axioms FieldClock.recurrence
#print axioms FieldClock.ratio
#print axioms FieldClock.normalization
#print axioms FieldClock.occupations
#print axioms FieldClock.alternatives
#print axioms FieldClock.differentClouds
#print axioms FieldClock.neverEnds
#print axioms FieldClock.squareObstruction
#print axioms FieldClock.traceAndGap
#print axioms FieldClock.threshold
#print axioms FieldClock.physical
#print axioms FieldClock.existsMode
#print axioms FieldClock.profile
#print axioms FieldClock.exterior
#print axioms FieldClock.normalizedWeight
#print axioms FieldClock.doublet
#print axioms FieldClock.singleEliminate
#print axioms FieldClock.singleShared
#print axioms FieldClock.fifth
#print axioms FieldClock.fourth
#print axioms FieldClock.singleRigid
#print axioms FieldClock.asymmetricNoSquare
#print axioms FieldClock.doubled
#print axioms FieldClock.readClock
#print axioms FieldClock.inverseLaunch
#print axioms FieldClock.formation
#print axioms FieldClock.rankOne
#print axioms FieldClock.Visitor.relay
#print axioms FieldClock.Visitor.swap
#print axioms FieldClock.Visitor.pathClock
#print axioms FieldClock.Visitor.fourSteps
#print axioms FieldClock.Visitor.seams
#print axioms FieldClock.Visitor.matching
#print axioms FieldClock.Visitor.unitPhase
#print axioms FieldClock.Visitor.bell
