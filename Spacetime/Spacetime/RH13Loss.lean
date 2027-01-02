module

public import Std

@[expose] public section

/-!
# ReturnHome XIII. Loss of the signed endpoint

All scalar statements use a linearly ordered field. No spectral theorem,
partial trace identity, free propagation or clock is assumed by importing this file.
Inputs to the scalarized model are stated as hypotheses.
-/

namespace ReturnHome.Loss

open Lean.Grind Std

set_option maxHeartbeats 1800000

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Four affine halves of |a| + |b| ≤ 1.
The diagonal values of the two Hermitian contractions are a+b and b-a. -/
def Diamond (a b : R) : Prop :=
  -1 ≤ a+b ∧ a+b ≤ 1 ∧ -1 ≤ b-a ∧ b-a ≤ 1

theorem scalarize (u v a b : R)
    (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1)
    (ha : 2*a = u-v) (hb : 2*b = u+v) :
    Diamond a b := by
  unfold Diamond
  grind

theorem diamond_disk (a b : R) (h : Diamond a b) :
    a^2+b^2 ≤ 1 := by
  unfold Diamond at h
  have h₁ : 0 ≤ 1+(a+b) := by grind
  have h₂ : 0 ≤ 1-(a+b) := by grind
  have h₃ : 0 ≤ 1+(b-a) := by grind
  have h₄ : 0 ≤ 1-(b-a) := by grind
  have p := OrderedRing.mul_nonneg h₁ h₂
  have q := OrderedRing.mul_nonneg h₃ h₄
  grind

/-- In fact the disk already suffices. The extra term quantifies strictness. -/
theorem disk_gap (a b : R) (h : a^2+b^2 ≤ 1) :
    (1+3*a)^2 + 3*b^2 + 5*(1-a^2) ≤ (3+a)^2 := by
  grind

theorem diamond (a b : R) (h : Diamond a b) :
    (1+3*a)^2 + 3*b^2 ≤ (3+a)^2 := by
  have k := disk_gap a b (diamond_disk a b h)
  have m := diamond_disk a b h
  have n := OrderedRing.sq_nonneg (a := b)
  grind

/-- A real polar witness restricted to the observation plane. -/
theorem projection (x y c d p : R) (unit : c^2+d^2 = 1)
    (hp : p = c*x+d*y) : p^2 ≤ x^2+y^2 := by
  have h := OrderedRing.sq_nonneg (a := c*y-d*x)
  have h₁ : (c*x+d*y)^2 + (c*y-d*x)^2 = (c^2+d^2)*(x^2+y^2) := by grind
  rw [unit] at h₁
  grind

/-- The sharper bound uses both diagonals, including their signs. -/
theorem quadratic (a b : R) (h : Diamond a b) :
    (1+3*a)^2+3*b^2 ≤ (2+a+a^2)^2 := by
  unfold Diamond at h
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ 1-a-b := by grind
    have hc : 0 ≤ 1-a+b := by grind
    have hd : 0 ≤ a+4 := by grind
    have z := OrderedRing.mul_nonneg hb hc
    have w := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hd)
      (OrderedRing.sq_nonneg (a := 1-a))
    grind
  · have hb : 0 ≤ 1+a-b := by grind
    have hc : 0 ≤ 1+a+b := by grind
    have hd : 0 ≤ -a := by grind
    have he : 0 ≤ 1+a := by grind
    have t := OrderedRing.mul_nonneg hd he
    have hf : 0 ≤ 8-a^2-a := by grind
    have z := OrderedRing.mul_nonneg hb hc
    have w := OrderedRing.mul_nonneg t hf
    grind

/-- The correction coefficient 1 is sharp at a=0, b=1, p=2. -/
theorem one (a b p : R) (h : Diamond a b)
    (hp : p^2 ≤ (1+3*a)^2+3*b^2) :
    p + (1-a^2) ≤ 3+a ∧ p ≤ 3+a := by
  have q := quadratic a b h
  have disk := diamond_disk a b h
  have t := OrderedRing.sq_nonneg (a := b)
  have u := OrderedRing.sq_nonneg (a := a)
  unfold Diamond at h
  by_cases le : p ≤ 2+a+a^2
  · grind
  · have s : 0 < p-(2+a+a^2) := by grind
    have v : 0 < p+(2+a+a^2) := by grind
    have z := OrderedRing.mul_pos s v
    grind

theorem polar (a b c d s p : R)
    (h : Diamond a b) (unit : c^2+d^2 = 1) (hs : s^2 = 3)
    (hp : p = c*(1+3*a) + d*(s*b)) :
    p + (1-a^2) ≤ 3+a ∧ p ≤ 3+a := by
  have z := projection (1+3*a) (s*b) c d p unit hp
  have r : (s*b)^2 = 3*b^2 := by
    have k : (s*b)^2 = s^2*b^2 := by grind
    rw [hs] at k
    exact k
  rw [r] at z
  exact one a b p h z

#print axioms scalarize
#print axioms diamond_disk
#print axioms disk_gap
#print axioms diamond
#print axioms projection
#print axioms quadratic
#print axioms one
#print axioms polar

end ReturnHome.Loss

namespace ReturnHome.Loss
open Lean.Grind Std
set_option maxHeartbeats 1800000

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- One scalar observation in a polar unitary's eigenbasis.
u and v are diagonal values on the positive and negative sign blocks.
c and d specify a witness phase (including its conjugation convention). -/
structure Row (R : Type) where
  mass : R
  u : R
  v : R
  a : R
  b : R
  c : R
  d : R

def Valid (x : Row R) : Prop :=
  0 ≤ x.mass ∧ (-1 ≤ x.u ∧ x.u ≤ 1) ∧ (-1 ≤ x.v ∧ x.v ≤ 1) ∧
  2*x.a = x.u-x.v ∧ 2*x.b = x.u+x.v ∧ x.c^2+x.d^2=1

def autoTerm (x : Row R) := x.mass*x.a
def slack (x : Row R) := x.mass*(1-x.a^2)
def score (s : R) (x : Row R) :=
  x.mass*(x.c*(1+3*x.a)+x.d*(s*x.b))

def total (g : Row R → R) : List (Row R) → R
  | [] => 0
  | x::xs => g x + total g xs

theorem single_row (s : R) (hs : s^2=3) (x : Row R) (ok : Valid x) :
    score s x + slack x ≤ 3*x.mass+autoTerm x ∧
    score s x ≤ 3*x.mass+autoTerm x ∧
    autoTerm x ≤ x.mass ∧ 0 ≤ slack x := by
  obtain ⟨hm,hu,hv,ha,hb,hcd⟩ := ok
  have ld := scalarize _ _ _ _ hu hv ha hb
  have a := polar x.a x.b x.c x.d s _ ld hcd hs rfl
  have b := diamond_disk _ _ ld
  have c := OrderedRing.sq_nonneg (a := x.b)
  have p := OrderedRing.mul_le_mul_of_nonneg_left a.1 hm
  have q := OrderedRing.mul_le_mul_of_nonneg_left a.2 hm
  have xbound : x.a ≤ 1 := by grind
  have z := OrderedRing.mul_le_mul_of_nonneg_left xbound hm
  have sb : 0 ≤ 1-x.a^2 := by grind
  have nn := OrderedRing.mul_nonneg hm sb
  unfold score slack autoTerm
  grind

theorem aggregate (s : R) (hs : s^2=3)
    (xs : List (Row R)) (ok : ∀ x ∈ xs, Valid x) :
    total (score s) xs + total slack xs ≤
       3*total Row.mass xs + total autoTerm xs ∧
    total (score s) xs ≤ 3*total Row.mass xs + total autoTerm xs ∧
    total autoTerm xs ≤ total Row.mass xs ∧ 0 ≤ total slack xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    have h := single_row s hs x (ok x (by simp))
    have ht := ih (by intro y hy; exact ok y (by simp [hy]))
    simp only [total]
    grind

/-- This is the scalar input from polar duality. The chosen basis and
unit phases achieve 4 times the visibility and dominate the two constant
real phase witnesses. No premise asserting either error slope is used. -/
structure Reading (s : R) (xs : List (Row R)) (r vis e : R) : Prop where
  rt : s^2=3
  valid : ∀ x ∈ xs, Valid x
  norm : total Row.mass xs = 1
  corr : total autoTerm xs = r
  best : total (score s) xs = 4*vis
  plus : total Row.mass xs + 3*total autoTerm xs ≤ total (score s) xs
  minus : -(total Row.mass xs + 3*total autoTerm xs) ≤ total (score s) xs
  bell : 2*e = 1-vis

variable {s r vis e : R} {xs : List (Row R)}

theorem visibility (m : Reading s xs r vis e) :
    1+3*r ≤ 4*vis ∧ -(1+3*r) ≤ 4*vis ∧
    4*vis ≤ 3+r ∧ 4*vis + total slack xs ≤ 3+r := by
  obtain ⟨hs,hv,norm,corr,best,plus,minus,_⟩ := m
  have h := aggregate s hs xs hv
  grind

theorem bell_price (m : Reading s xs r vis e) :
    1-r ≤ 8*e ∧ 8*e ≤ 3*(1-r) ∧
    1-r + total slack xs ≤ 8*e := by
  have h := visibility m
  have he := m.bell
  grind

def second (x : Row R) := x.mass*x.a^2

theorem split_mass (xs : List (Row R)) :
    total slack xs + total second xs = total Row.mass xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    simp only [total, slack, second] at *
    grind

/-- When S = tr(A²), diagBound follows from dropping the off-diagonal
squares of a Hermitian A. This additional matrix fact is an explicit input. -/
theorem stability (m : Reading s xs r vis e) (S : R)
    (diagBound : total second xs ≤ S) :
    (1-r)+(1-S) ≤ 8*e := by
  have h := bell_price m
  have n := m.norm
  have z := split_mass xs
  grind

theorem lower_equality (m : Reading s xs r vis e) (eq : 8*e=1-r)
    (x : Row R) (mem : x ∈ xs) (mass : 0 < x.mass) :
    (x.a=1 ∨ x.a= -1) ∧ x.b=0 := by
  have h := bell_price m
  have hv := m.valid x mem
  have disk := diamond_disk x.a x.b
    (scalarize _ _ _ _ hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1)
  have aux : ∀ ys : List (Row R), (∀ z ∈ ys, Valid z) →
      x ∈ ys → slack x ≤ total slack ys := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro ok hy
      have yl : 0 ≤ slack y := (single_row s m.rt y (ok y (by simp))).2.2.2
      have tlok : ∀ z ∈ ys, Valid z := by intro z hz; exact ok z (by simp [hz])
      have tl : 0 ≤ total slack ys := (aggregate s m.rt ys tlok).2.2.2
      simp only [total]
      rcases List.mem_cons.mp hy with hd | ht
      · rw [hd]
        grind
      · have z := ih tlok ht
        grind
  have z := aux xs m.valid mem
  have k : 0 ≤ slack x := (single_row s m.rt x hv).2.2.2
  have z' : slack x = 0 := by grind
  unfold slack at z'
  have k' := Field.of_mul_eq_zero z'
  have a : (x.a-1)*(x.a+1)=0 := by grind
  have b := Field.of_mul_eq_zero a
  have nn := OrderedRing.sq_nonneg (a := x.b)
  have bb : x.b*x.b=0 := by grind
  have := Field.of_mul_eq_zero bb
  grind

theorem perfect_iff (m : Reading s xs r vis e) :
    e = 0 ↔ r = 1 := by
  have h := bell_price m
  grind

/-- A single actual lag below the correlation ceiling defeats a uniform
service target strictly beneath the corresponding lower price. -/
theorem one_lag (m : Reading s xs r vis e) (r₀ threshold : R)
    (ceiling : r ≤ r₀) (target : 8*threshold < 1-r₀) :
    threshold < e := by
  have h := bell_price m
  grind

#print axioms single_row
#print axioms aggregate
#print axioms visibility
#print axioms bell_price
#print axioms split_mass
#print axioms stability
#print axioms lower_equality
#print axioms perfect_iff
#print axioms one_lag

end ReturnHome.Loss

namespace ReturnHome.Loss
open Lean.Grind Std
set_option maxHeartbeats 1800000

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/- Components of the two nontrivial cube roots are supplied via the
equations for their real and imaginary parts. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem xx_polynomial (a re im : R) (r : 2*re = -1) (i : 4*im^2=3)
    (four : (4 : R) ≠ 0) :
    (1+a+(1-a)*re)^2 + ((1-a)*im)^2 = 1+3*a^2 := by
  have eq : 4*((1+a+(1-a)*re)^2 + ((1-a)*im)^2 - (1+3*a^2)) = 0 := by
    grind
  have z := Field.of_mul_eq_zero eq
  grind

/-- Bounds for the normalized XX visibility with 4 v² = 1+3 a². -/
theorem xx_visibility (a v : R) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hv : 0 ≤ v) (h : 4*v^2 = 1+3*a^2) :
    1+3*a ≤ 4*v ∧ 2*v ≤ 1+a ∧ 1 ≤ 2*v ∧ v ≤ 1 := by
  have gap := OrderedRing.sq_nonneg (a := 1-a)
  have pos := OrderedRing.sq_nonneg (a := a)
  have c : 0 ≤ 1-a := by grind
  have k := OrderedRing.mul_nonneg ha c
  have lo : 1+3*a ≤ 4*v := by
    by_cases h' : 1+3*a ≤ 4*v
    · exact h'
    · have s : 0 < (1+3*a)-4*v := by grind
      have t : 0 < (1+3*a)+4*v := by grind
      have z := OrderedRing.mul_pos s t
      grind
  have hi : 2*v ≤ 1+a := by
    by_cases h' : 2*v ≤ 1+a
    · exact h'
    · have s : 0 < 2*v-(1+a) := by grind
      have t : 0 < 2*v+(1+a) := by grind
      have z := OrderedRing.mul_pos s t
      grind
  have half : 1 ≤ 2*v := by
    by_cases h' : 1 ≤ 2*v
    · exact h'
    · have s : 0 < 1-2*v := by grind
      have t : 0 < 1+2*v := by grind
      have z := OrderedRing.mul_pos s t
      grind
  grind

theorem xx_price (a v e : R) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hv : 0 ≤ v) (h : 4*v^2 = 1+3*a^2) (bell : 2*e=1-v) :
    16*e*(1-e)=3*(1-a^2) ∧
    1-a ≤ 4*e ∧ 8*e ≤ 3*(1-a) ∧
    (e=0 ↔ a=1) ∧ (4*e=1 ↔ a=0) := by
  have vis := xx_visibility a v ha hb hv h
  have one : 4*e=1 ↔ a=0 := by
    constructor
    · intro he
      have az : a*a=0 := by grind
      have := Field.of_mul_eq_zero az
      grind
    · intro hz
      grind
  grind

/-- The phase-component specification already implies the full price
estimate on a free line, with no assumption about the function of time a. -/
theorem xx_from_components (a re im v e : R) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hr : 2*re = -1) (hi : 4*im^2=3) (hv : 0 ≤ v)
    (trace : 4*v^2 = (1+a+(1-a)*re)^2 + ((1-a)*im)^2)
    (bell : 2*e=1-v) :
    16*e*(1-e)=3*(1-a^2) ∧
    1-a ≤ 4*e ∧ 8*e ≤ 3*(1-a) ∧
    (e=0 ↔ a=1) ∧ (4*e=1 ↔ a=0) := by
  rw [xx_polynomial a re im hr hi (by grind)] at trace
  exact xx_price a v e ha hb hv trace bell

/-- The gap to the upper slope is exactly second order. The two
uniform quadratic coefficients are sharp at opposite ends. -/
theorem xx_gap (a v e : R) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hv : 0 ≤ v) (h : 4*v^2 = 1+3*a^2) (bell : 2*e=1-v) :
    (3*(1-a)-8*e)*(4*v+1+3*a) = 3*(1-a)^2 ∧
    3*(1-a)^2 ≤ 8*(3*(1-a)-8*e) ∧
    3*(1-a)-8*e ≤ (1-a)^2 ∧
    1-a+(1-a^2) ≤ 8*e := by
  have vis := xx_visibility a v ha hb hv h
  have price := xx_price a v e ha hb hv h bell
  have eq : (3*(1-a)-8*e)*(4*v+1+3*a) = 3*(1-a)^2 := by
    rw [show 3*(1-a)-8*e = 4*v-1-3*a by grind]
    grind
  have hi : 0 ≤ 8-(4*v+1+3*a) := by grind
  have lo : 0 ≤ 4*v+1+3*a-3 := by grind
  have gap : 0 ≤ 3*(1-a)-8*e := by grind
  have h₁ := OrderedRing.mul_nonneg gap hi
  have h₂ := OrderedRing.mul_nonneg gap lo
  grind

#print axioms xx_polynomial
#print axioms xx_visibility
#print axioms xx_price
#print axioms xx_from_components
#print axioms xx_gap

end ReturnHome.Loss
