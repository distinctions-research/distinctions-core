module

public import Std

@[expose] public section

/-! Through strict, the K4 estimate from ReturnHome XV is replayed here
under a fresh namespace. The new equal-trio transfer is below. -/
namespace ReturnHome.Ballistic
open Lean.Grind
set_option maxHeartbeats 2000000
variable {K : Type} [CommRing K]

theorem axes (x y z : K) :
    (x+z)^2 + (-y-z)^2 + (-x+y)^2 + (x+y)^2 + (-y+z)^2 + (x-z)^2 =
    4*(x^2+y^2+z^2) := by grind

def projSq (a b c d e f : K) :=
  (a-c+d+f)^2 + (-b+c+d-e)^2 + (a-b+e-f)^2

theorem residual (a b c d e f : K) :
    4*(a^2+b^2+c^2+d^2+e^2+f^2) - projSq a b c d e f =
    (a+b+c)^2 + (-a+d+e)^2 + (-b-d+f)^2 + (-c-e-f)^2 := by
  unfold projSq
  grind

def excess (a c s : K) := 4*(a*s)^2 - 2*a*(1-c)
theorem square (a c s : K) (h : s^2 + c^2 = 1) :
    4*excess a c s = (4*a-1)^2 - (4*a*c-1)^2 := by
  unfold excess
  grind

theorem factor (a c s : K) (h : s^2 + c^2 = 1) :
    excess a c s = a*(1-c)*(4*a*(1+c)-2) := by
  unfold excess
  grind

def pay (x y : K) := 2*(x^2+y^2)-1

theorem complement (x y z w : K) (h : x^2+y^2+z^2+w^2=1) :
    pay x y + pay z w = 0 := by
  unfold pay
  grind

theorem six (x y z w : K) (h : x^2+y^2+z^2+w^2=1) :
    (pay x y)^2 + (pay x z)^2 + (pay x w)^2 =
    (x^2-y^2)^2 + (x^2-z^2)^2 + (x^2-w^2)^2 +
    (y^2-z^2)^2 + (y^2-w^2)^2 + (z^2-w^2)^2 := by
  unfold pay
  grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing

theorem project (a b c d e f : K) :
    projSq a b c d e f ≤ 4*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  have := residual a b c d e f
  have := sq_nonneg (a:=a+b+c)
  have := sq_nonneg (a:= -a+d+e)
  have := sq_nonneg (a:= -b-d+f)
  have := sq_nonneg (a:= -c-e-f)
  grind

theorem lower (x y : K) : 4*(x*y)-1 ≤ pay x y := by
  have := sq_nonneg (a:=x-y)
  unfold pay
  grind

theorem tiny (a c s : K) (ha : 0 ≤ a) (hc : c ≤ 1)
    (h : s^2+c^2=1) (t : 4*a ≤ 1) : excess a c s ≤ 0 := by
  rw [factor _ _ _ h]
  have := mul_nonneg ha (show 0 ≤ 1-c by grind)
  have hh := mul_nonneg this (show 0 ≤ 2 - 4*a*(1+c) by
    have := mul_le_mul_of_nonneg_left hc ha
    grind)
  grind

theorem cost (a c s v : K) (ha : 0 ≤ a) (hc : c ≤ 1)
    (h : s^2+c^2=1) (t : 4*a-1 ≤ v) : 4*excess a c s ≤ v^2 := by
  by_cases hsmall : 4*a ≤ 1
  · have := tiny a c s ha hc h hsmall
    have := sq_nonneg (a:=v)
    grind
  rw [square _ _ _ h]
  have := sq_nonneg (a:=4*a*c-1)
  have := mul_nonneg (show 0 ≤ v-(4*a-1) by grind)
    (show 0 ≤ v+(4*a-1) by grind)
  grind

theorem paired (x y z w c s d t : K)
    (h : x^2+y^2+z^2+w^2=1) (a : 0 ≤ x*y) (b : 0 ≤ z*w)
    (u : c ≤ 1) (v : d ≤ 1) (p : s^2+c^2=1) (q : t^2+d^2=1) :
    4*(excess (x*y) c s + excess (z*w) d t) ≤ (pay x y)^2 := by
  have H := complement x y z w h
  have l := lower x y
  have r := lower z w
  by_cases hsmall : pay x y ≤ 0
  · have := tiny _ _ _ a u p (by grind)
    have := cost _ _ _ _ b v q r
    have he : pay z w = -pay x y := by grind
    rw [he] at this
    grind
  have := tiny _ _ _ b v q (by grind)
  have := cost _ _ _ _ a u p l
  grind

/-- The squared radial difference pays for the magnitude imbalance. -/
theorem variation (x y : K) (h : x^2+y^2 ≤ 1) :
    (x^2-y^2)^2 ≤ 2*(x-y)^2 := by
  have hh := sq_nonneg (a:=x-y)
  have := mul_nonneg hh (show 0 ≤ 2 - (x+y)^2 by grind)
  grind

structure Phase (K : Type) [CommRing K] [LE K] where
  c : K
  s : K
  upper : c ≤ 1
  circle : s^2+c^2 = 1

def current (x y : K) (p : Phase K) := x*y*p.s
def energy (x y : K) (p : Phase K) := (x-y)^2 + 2*(x*y)*(1-p.c)

theorem payment (x y z w : K) (p q : Phase K)
    (h : x^2+y^2+z^2+w^2 = 1) (a : 0 ≤ x*y) (b : 0 ≤ z*w) :
    4*(4*((current x y p)^2 + (current z w q)^2) -
      (energy x y p + energy z w q)) ≤
    (pay x y)^2 - 4*((x-y)^2+(z-w)^2) := by
  have h1 := paired x y z w p.c p.s q.c q.s h a b p.upper q.upper p.circle q.circle
  unfold excess at h1
  unfold current energy
  grind

def radial (x y z w : K) :=
  (x-y)^2 + (x-z)^2 + (x-w)^2 + (y-z)^2 + (y-w)^2 + (z-w)^2

theorem budget (x y z w : K) (h : x^2+y^2+z^2+w^2 = 1) :
    (pay x y)^2 + (pay x z)^2 + (pay x w)^2 ≤ 2*radial x y z w := by
  rw [six x y z w h]
  unfold radial
  have := sq_nonneg (a:=x)
  have := sq_nonneg (a:=y)
  have := sq_nonneg (a:=z)
  have := sq_nonneg (a:=w)
  have := variation x y (by grind)
  have := variation x z (by grind)
  have := variation x w (by grind)
  have := variation y z (by grind)
  have := variation y w (by grind)
  have := variation z w (by grind)
  grind

def total (x y z w : K) (a b c d e f : Phase K) :=
  energy x y a + energy x z b + energy x w c +
  energy y z d + energy y w e + energy z w f

def numerator (x y z w : K) (a b c d e f : Phase K) :=
  projSq (current x y a) (current x z b) (current x w c)
    (current y z d) (current y w e) (current z w f)

/-- Stronger than the non-strict projected velocity bound by half of
the radial imbalance. No eigenvector condition is required. -/
theorem velocity (x y z w : K) (a b c d e f : Phase K)
    (h : x^2+y^2+z^2+w^2 = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    2 * numerator x y z w a b c d e f + radial x y z w ≤
    2 * total x y z w a b c d e f := by
  have p := payment x y z w a f h (mul_nonneg hx hy) (mul_nonneg hz hw)
  have q := payment x z y w b e (by grind) (mul_nonneg hx hz) (mul_nonneg hy hw)
  have r := payment x w y z c d (by grind) (mul_nonneg hx hw) (mul_nonneg hy hz)
  have u := budget x y z w h
  have v := project (current x y a) (current x z b) (current x w c)
    (current y z d) (current y w e) (current z w f)
  unfold radial at u
  unfold numerator radial total
  grind

theorem radial_pos (x y z w : K) : 0 ≤ radial x y z w := by
  have := sq_nonneg (a:=x-y)
  have := sq_nonneg (a:=x-z)
  have := sq_nonneg (a:=x-w)
  have := sq_nonneg (a:=y-z)
  have := sq_nonneg (a:=y-w)
  have := sq_nonneg (a:=z-w)
  unfold radial
  grind

theorem upper_bound (x y z w : K) (a b c d e f : Phase K)
    (h : x^2+y^2+z^2+w^2 = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    numerator x y z w a b c d e f ≤ total x y z w a b c d e f := by
  have := velocity x y z w a b c d e f h hx hy hz hw
  have := radial_pos x y z w
  grind

theorem radial_zero (x y z w : K) (h : radial x y z w = 0) :
    x=y ∧ x=z ∧ x=w := by
  have := sq_nonneg (a:=x-y)
  have := sq_nonneg (a:=x-z)
  have := sq_nonneg (a:=x-w)
  have := sq_nonneg (a:=y-z)
  have := sq_nonneg (a:=y-w)
  have := sq_nonneg (a:=z-w)
  unfold radial at h
  have sep : ∀ i j : K, (i-j)^2 = 0 → i=j := by
    intro i j he
    by_cases lt : i < j
    · have u : 0 < j-i := by grind
      have := mul_pos u u
      rw [show (j-i)*(j-i)=(i-j)^2 by grind, he] at this
      grind
    by_cases gt : j < i
    · have u : 0 < i-j := by grind
      have := mul_pos u u
      rw [show (i-j)*(i-j)=(i-j)^2 by grind, he] at this
      grind
    grind
  exact ⟨sep _ _ (by grind),sep _ _ (by grind),sep _ _ (by grind)⟩

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem flat (x : K) (p : Phase K) (h : 4*x^2=1) :
    4*(current x x p)^2 + (energy x x p)^2 = energy x x p := by
  have := p.circle
  unfold current energy
  grind

theorem flat_gap (x : K) (a b c d e f : Phase K) (h : 4*x^2=1) :
    6 * numerator x x x x a b c d e f + (total x x x x a b c d e f)^2 ≤
    6 * total x x x x a b c d e f := by
  have u := project (current x x a) (current x x b) (current x x c)
    (current x x d) (current x x e) (current x x f)
  have := flat x a h
  have := flat x b h
  have := flat x c h
  have := flat x d h
  have := flat x e h
  have := flat x f h
  have := sq_nonneg (a:=6 * energy x x a - total x x x x a b c d e f)
  have := sq_nonneg (a:=6 * energy x x b - total x x x x a b c d e f)
  have := sq_nonneg (a:=6 * energy x x c - total x x x x a b c d e f)
  have := sq_nonneg (a:=6 * energy x x d - total x x x x a b c d e f)
  have := sq_nonneg (a:=6 * energy x x e - total x x x x a b c d e f)
  have := sq_nonneg (a:=6 * energy x x f - total x x x x a b c d e f)
  unfold total at *
  unfold numerator
  grind

theorem strict (x y z w : K) (a b c d e f : Phase K)
    (h : x^2+y^2+z^2+w^2 = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (pos : 0 < total x y z w a b c d e f) :
    numerator x y z w a b c d e f < total x y z w a b c d e f := by
  have := velocity x y z w a b c d e f h hx hy hz hw
  have := radial_pos x y z w
  by_cases r : radial x y z w = 0
  · obtain ⟨rfl,rfl,rfl⟩ := radial_zero x y z w r
    have := flat_gap x a b c d e f (by grind)
    have := mul_pos pos pos
    grind
  grind


/-! Transfer to equal trios. In the derivative relation v is the square
of the group speed divided by g². t is the low Laplacian eigenvalue. -/

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem dispersion (t : K) : 9-(3-t)^2 = t*(6-t) := by grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem gap (t : K) :
    6*(6-t)-4*(3-t)^2 = 2*t*(9-2*t) := by grind

theorem ray (t N v : K) (lo : 0 < t) (hi : t ≤ 3) (h : N ≤ t)
    (chain : 9*t*(6-t)*v = 4*(3-t)^2*N) : 3*v < 2 := by
  have a := mul_le_mul_of_nonneg_left h (sq_nonneg (a:=3-t))
  have p := mul_pos lo (show 0 < 9-2*t by grind)
  have d := mul_pos lo (show 0 < 6-t by grind)
  have k := mul_pos lo p
  by_cases e : 3*v < 2
  · exact e
  have := mul_nonneg (show 0 ≤ t*(6-t) by grind) (show 0 ≤ 3*v-2 by grind)
  grind

theorem all_bands (x y z w : K) (a b c d e f : Phase K) (v : K)
    (h : x^2+y^2+z^2+w^2=1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (t : K) (ht : t=total x y z w a b c d e f)
    (lo : 0 < t) (hi : t ≤ 3)
    (chain : 9*t*(6-t)*v = 4*(3-t)^2*numerator x y z w a b c d e f) :
    3*v < 2 := by
  apply ray t _ v lo hi _ chain
  rw [ht]
  exact upper_bound x y z w a b c d e f h hx hy hz hw

theorem speed (g v : K) (hg : 0 < g^2) (h : 3*v < 2) :
    3*(g^2*v)<2*g^2 := by
  have := mul_lt_mul_of_pos_left h hg
  grind

#print axioms axes
#print axioms residual
#print axioms square
#print axioms factor
#print axioms complement
#print axioms six
#print axioms project
#print axioms lower
#print axioms tiny
#print axioms cost
#print axioms paired
#print axioms variation
#print axioms payment
#print axioms budget
#print axioms velocity
#print axioms radial_pos
#print axioms upper_bound
#print axioms radial_zero
#print axioms flat
#print axioms flat_gap
#print axioms strict
#print axioms dispersion
#print axioms gap
#print axioms ray
#print axioms all_bands
#print axioms speed
end ReturnHome.Ballistic
