module

public import Std

@[expose] public section

/-!
# ReturnHome XII. Algebraic consequences of a mixed triangle identity

Travel factors are treated as elements of a field. Positivity is used only via
the explicit nonvanishing hypotheses. Neither a topology nor a time evolution
is included in these algebraic consequences.
-/

namespace ReturnHome.Triangle

open Lean.Grind

set_option maxHeartbeats 2000000

variable {R X : Type} [Field R]

theorem cancel (a x y : R) (ha : a ≠ 0) (h : a*x = a*y) : x = y := by
  have z : a*(x-y) = 0 := by grind
  have zz := Field.of_mul_eq_zero z
  grind

def trip (u v : X → X → R) (a x y : X) : R := u a x * v x y * u y a

/-- Each measured factor has the destination clock in the numerator. -/
def measured (c : X → R) (u : X → X → R) (x y : X) : R := c y * u x y / c x

theorem unchanged (c : X → R) (u v : X → X → R) (a x y : X)
    (nz : ∀ z, c z ≠ 0) :
    trip (measured c u) (measured c v) a x y = trip u v a x y := by
  have ja := Field.mul_inv_cancel (nz a)
  have jx := Field.mul_inv_cancel (nz x)
  have jy := Field.mul_inv_cancel (nz y)
  simp only [trip,measured,Field.div_eq_mul_inv]
  grind

/-- The potential is the inward multiplier divided by the outward one. -/
def potential (u : X → X → R) (a x : X) := u x a / u a x

theorem factor (u : X → X → R) (a x : X) (nz : u a x ≠ 0) :
    u x a = u a x * potential u a x := by
  have h := Field.mul_inv_cancel nz
  simp only [potential,Field.div_eq_mul_inv]
  grind

theorem mixed (u v : X → X → R) (a : X)
    (nz : ∀ z, u a z ≠ 0)
    (symmetry : ∀ x y, trip u v a x y = trip u v a y x) (x y : X) :
    v x y * potential u a y = v y x * potential u a x := by
  have s := symmetry x y
  unfold trip at s
  rw [factor u a x (nz x),factor u a y (nz y)] at s
  apply cancel (u a x) _ _ (nz x)
  apply cancel (u a y) _ _ (nz y)
  grind

theorem shared (u v : X → X → R) (a : X)
    (hu : ∀ z, u a z ≠ 0) (hv : ∀ z, v a z ≠ 0)
    (symmetry : ∀ x y, trip u v a x y = trip u v a y x) (x : X) :
    potential u a x = potential v a x := by
  have z : potential u a a = 1 := by
    rw [potential,Field.div_eq_mul_inv,Field.mul_inv_cancel (hu a)]
  have e := mixed u v a hu symmetry x a
  rw [z, factor v a x (hv x)] at e
  apply cancel (v a x) _ _ (hv x)
  grind

def radial (p q t : R) := (1-p*t)*(1+q*t)

/-- Measurements at distances s and 2s are represented by scaling the slopes by s. -/
theorem two_samples (p q u v : R) (sep : q+u ≠ 0) (two_ne : (2 : R) ≠ 0)
    (one : radial p q 1 = radial u v 1) (two : radial p q 2 = radial u v 2) :
    p = u ∧ q = v := by
  unfold radial at one two
  have x : p*q = u*v := by
    apply cancel 2 _ _ two_ne
    grind
  have y : q-p = v-u := by grind
  have z : (p-u)*(q+u) = 0 := by grind
  have t := Field.of_mul_eq_zero z
  grind


/-- Sharing of outward and inward slopes along one ray. Inputs p,q,r,s are
the two direction slopes in units of the near sample distance. -/
theorem mixed_samples (u v : X → X → R) (a x y : X)
    (c : X → R) (hc : ∀ z, c z ≠ 0)
    (hu : ∀ z, u a z ≠ 0) (hv : ∀ z, v a z ≠ 0)
    (symmetry : ∀ m n, trip (measured c u) (measured c v) a m n =
                         trip (measured c u) (measured c v) a n m)
    (p q r s : R) (sep : q+r ≠ 0) (two_ne : (2 : R) ≠ 0)
    (nearU : potential u a x = radial p q 1)
    (farU : potential u a y = radial p q 2)
    (nearV : potential v a x = radial r s 1)
    (farV : potential v a y = radial r s 2) :
    p = r ∧ q = s := by
  have t : ∀ m n, trip u v a m n = trip u v a n m := by
    intro m n
    rw [← unchanged c u v a m n hc, ← unchanged c u v a n m hc]
    exact symmetry m n
  apply two_samples p q r s sep two_ne
  · rw [← nearU,← nearV]
    exact shared u v a hu hv t x
  · rw [← farU,← farV]
    exact shared u v a hu hv t y

def chord (l r t : R) := (r-t)*(t-l)

/-- On a chord whose endpoints have parameters l,r, take x,y with parameters
s,t in increasing order. Two cross-multiplied wedge formulas are supplied. -/
theorem wedge (u v : X → X → R) (a x y : X)
    (nz : ∀ z, u a z ≠ 0)
    (symmetry : ∀ m n, trip u v a m n = trip u v a n m)
    (l r s t : R)
    (fwd : (r-t)*v x y = r-s)
    (bwd : (s-l)*v y x = t-l) :
    chord l r s * potential u a y = chord l r t * potential u a x := by
  have h := mixed u v a nz symmetry x y
  unfold chord
  rw [← fwd,← bwd]
  grind

theorem chord_law (l r a t Fₐ Ft : R)
    (eq : chord l r a * Ft = chord l r t * Fₐ) (nz : chord l r a ≠ 0) :
    Ft = (Fₐ / chord l r a) * chord l r t := by
  have h := Field.mul_inv_cancel nz
  rw [Field.div_eq_mul_inv]
  grind

#print axioms mixed_samples
#print axioms wedge
#print axioms chord_law

#print axioms unchanged
#print axioms mixed
#print axioms shared
#print axioms two_samples

end ReturnHome.Triangle

namespace ReturnHome.Polarization
open Lean.Grind

set_option maxHeartbeats 4000000

variable {R : Type} [Field R]

def quadratic (f : R → R) : Prop :=
  ∃ a b c : R, ∀ t : R,
    (t = 0 ∨ t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2) → f t = a+b*t+c*t*t

theorem even (f : R → R) (h : quadratic f) :
    f 2 + f (-2) - 2 * f 0 = 4 * (f 1 + f (-1) - 2 * f 0) := by
  obtain ⟨a,b,c,h⟩ := h
  rw [h 2 (by simp),h (-2) (by simp),h 0 (by simp),h 1 (by simp),h (-1) (by simp)]
  grind

theorem odd (f : R → R) (h : quadratic f) :
    f 2 - f (-2) = 2 * (f 1 - f (-1)) := by
  obtain ⟨a,b,c,h⟩ := h
  rw [h 2 (by simp),h (-2) (by simp),h 1 (by simp),h (-1) (by simp)]
  grind

/-- Rows and columns are restrictions to parallel lines through the grid.
Diagonal scaling of the even centered part rules out a fourth-degree remainder. -/
theorem parallelogram (q : R → R → R)
    (row : ∀ x, (x = 1 ∨ x = 2) → quadratic (q x)) (col : ∀ y, (y = 1 ∨ y = 2) → quadratic (fun x => q x y))
    (sym : ∀ x y, q (-x) (-y) = q x y)
    (hom : ∀ x y, q (2*x) (2*y) = 4*q x y)
    (twelve : (12 : R) ≠ 0) :
    q 1 1 + q 1 (-1) = 2 * (q 1 0 + q 0 1) := by
  have a := even (q 2) (row 2 (by simp))
  have b := even _ (col 1 (by simp))
  have c := hom 1 1
  have d := hom 1 (-1)
  have e := hom 1 0
  have f := sym 2 (-1)
  have g := sym 1 (-1)
  apply Triangle.cancel 12 _ _ twelve
  grind

/-- The odd part, scaling in degree one, cannot have a cubic remainder. -/
theorem jensen (p : R → R → R)
    (row : ∀ x, (x = 1 ∨ x = 2) → quadratic (p x)) (col : ∀ y, (y = 1 ∨ y = 2) → quadratic (fun x => p x y))
    (anti : ∀ x y, p (-x) (-y) = -p x y)
    (hom : ∀ x y, p (2*x) (2*y) = 2*p x y)
    (six : (6 : R) ≠ 0) :
    p 1 1 + p 1 (-1) = 2 * p 1 0 := by
  have a := even (p 2) (row 2 (by simp))
  have b := odd _ (col 1 (by simp))
  have c := hom 1 1
  have d := hom 1 (-1)
  have e := hom 1 0
  have f := anti 2 (-1)
  have g := anti 1 (-1)
  apply Triangle.cancel 6 _ _ six
  grind

theorem additive (p : R → R → R)
    (row : ∀ x, (x = 1 ∨ x = 2) → quadratic (p x)) (col : ∀ y, (y = 1 ∨ y = 2) → quadratic (fun x => p x y))
    (anti : ∀ x y, p (-x) (-y) = -p x y)
    (hom : ∀ x y, p (2*x) (2*y) = 2*p x y)
    (two : (2 : R) ≠ 0) (six : (6 : R) ≠ 0) :
    p 1 1 = p 1 0 + p 0 1 := by
  have a := jensen p row col anti hom six
  have b := jensen (fun x y => p y x) col row
    (fun x y => anti y x) (fun x y => hom y x) six
  have c := anti 1 (-1)
  apply Triangle.cancel 2 _ _ two
  grind

#print axioms parallelogram
#print axioms additive
end ReturnHome.Polarization

namespace ReturnHome.Polarization
open Lean.Grind
set_option maxHeartbeats 3000000
variable {R : Type} [Field R]

def shear2 (p q : R → R → R) (x y : R) := q x y - p x y
def product (p q : R → R → R) (x y : R) := p x y * q x y
def norm4 (p q : R → R → R) (x y : R) := (p x y + q x y)*(p x y + q x y)

/-- Times four avoids divisions. The square term has twice the clock shear. -/
theorem square (p q : R → R → R) (x y t : R) :
    4*(t-p x y)*(t+q x y) =
      (2*t + shear2 p q x y)*(2*t + shear2 p q x y) - norm4 p q x y := by
  unfold shear2 norm4
  grind

theorem combine (p q : R → R → R)
    (reverse : ∀ x y, p (-x) (-y) = q x y)
    (dilate : ∀ x y, p (2*x) (2*y) = 2*p x y)
    (rowS : ∀ x, (x = 1 ∨ x = 2) → quadratic (shear2 p q x))
    (colS : ∀ y, (y = 1 ∨ y = 2) → quadratic (fun x => shear2 p q x y))
    (rowP : ∀ x, (x = 1 ∨ x = 2) → quadratic (product p q x))
    (colP : ∀ y, (y = 1 ∨ y = 2) → quadratic (fun x => product p q x y))
    (two : (2 : R) ≠ 0) (six : (6 : R) ≠ 0) (twelve : (12 : R) ≠ 0) :
    shear2 p q 1 1 = shear2 p q 1 0 + shear2 p q 0 1 ∧
    norm4 p q 1 1 + norm4 p q 1 (-1) = 2*(norm4 p q 1 0 + norm4 p q 0 1) := by
  have rev : ∀ x y, q (-x) (-y) = p x y := by
    intro x y
    rw [← reverse (-x) (-y),AddCommGroup.neg_neg,AddCommGroup.neg_neg]
  have dil : ∀ x y, q (2*x) (2*y) = 2*q x y := by
    intro x y
    rw [← reverse (2*x) (2*y),← reverse x y]
    have a (z : R) : -(2*z) = 2*(-z) := by grind
    rw [a x,a y,dilate]
  have anti : ∀ x y, shear2 p q (-x) (-y) = -shear2 p q x y := by
    intro x y
    unfold shear2
    rw [rev,reverse]
    grind
  have hom : ∀ x y, shear2 p q (2*x) (2*y) = 2*shear2 p q x y := by
    intro x y
    unfold shear2
    rw [dil,dilate]
    grind
  have sym : ∀ x y, product p q (-x) (-y) = product p q x y := by
    intro x y
    unfold product
    rw [rev,reverse]
    grind
  have deg : ∀ x y, product p q (2*x) (2*y) = 4 * product p q x y := by
    intro x y
    unfold product
    rw [dilate,dil]
    grind
  have a := additive _ rowS colS anti hom two six
  have j := jensen _ rowS colS anti hom six
  have b := parallelogram _ rowP colP sym deg twelve
  refine ⟨a,?_⟩
  clear anti hom sym deg reverse rev dilate dil
  unfold norm4
  unfold product at b
  unfold shear2 at a j
  grind

#print axioms square
#print axioms combine
end ReturnHome.Polarization

namespace ReturnHome.Polarization
open Lean.Grind
set_option maxHeartbeats 3000000

variable {R : Type} [Field R]

def factor (p q : R → R) (t : R) := (1-p t)*(1+q t)

/-- At a fixed row or column, split the two opposite radial potentials into
their odd and even parts without a differentiability assumption. -/
theorem split_factor (p q : R → R) (f : quadratic (factor p q))
    (b : quadratic (factor q p)) (two : (2 : R) ≠ 0) :
    quadratic (fun t => q t - p t) ∧ quadratic (fun t => p t * q t) := by
  obtain ⟨a,c,e,F⟩ := f
  obtain ⟨b,d,g,G⟩ := b
  constructor
  · refine ⟨(a-b)/2,(c-d)/2,(e-g)/2,?_⟩
    intro t h
    have f := F t h
    have g := G t h
    unfold factor at f g
    apply Triangle.cancel 2 _ _ two
    have i := Field.mul_inv_cancel two
    simp only [Field.div_eq_mul_inv]
    grind
  · refine ⟨1-(a+b)/2,-(c+d)/2,-(e+g)/2,?_⟩
    intro t h
    have f := F t h
    have g := G t h
    unfold factor at f g
    apply Triangle.cancel 2 _ _ two
    have i := Field.mul_inv_cancel two
    simp only [Field.div_eq_mul_inv]
    grind

def grid (p q : R → R → R) :=
  (∀ x, (x = 1 ∨ x = 2) → quadratic (factor (p x) (q x))) ∧
  (∀ y, (y = 1 ∨ y = 2) → quadratic (factor (fun x => p x y) (fun x => q x y)))

theorem grid_law (p q : R → R → R)
    (reverse : ∀ x y, p (-x) (-y) = q x y)
    (dilate : ∀ x y, p (2*x) (2*y) = 2*p x y)
    (f : grid p q) (b : grid q p)
    (two : (2 : R) ≠ 0) (six : (6 : R) ≠ 0) (twelve : (12 : R) ≠ 0) :
    shear2 p q 1 1 = shear2 p q 1 0 + shear2 p q 0 1 ∧
    norm4 p q 1 1 + norm4 p q 1 (-1) = 2*(norm4 p q 1 0 + norm4 p q 0 1) :=
  combine p q reverse dilate
    (fun x h => (split_factor _ _ (f.1 x h) (b.1 x h) two).1)
    (fun y h => (split_factor _ _ (f.2 y h) (b.2 y h) two).1)
    (fun x h => (split_factor _ _ (f.1 x h) (b.1 x h) two).2)
    (fun y h => (split_factor _ _ (f.2 y h) (b.2 y h) two).2)
    two six twelve

#print axioms grid_law
end ReturnHome.Polarization
