module

public import Std

@[expose] public section

/-!
Finite three-demand test. Each element of v gives one real coordinate
of each endpoint. Work over an arbitrary linearly ordered field using Std.
For trace squares one can record real and imaginary entries separately.
An arbitrary affine contribution to the measured scalar cancels.
-/
namespace TraceMix

open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

abbrev Coordinates (R : Type) := List (R × R)

def sq (v : Coordinates R) (a b : R) : R :=
  (v.map (fun xy => (a*xy.1+b*xy.2)^2)).sum

def value (v : Coordinates R) (x y a b : R) : R :=
  sq v a b + a*x + b*y

/-- An interval of radius e around the same reference c in all trials. -/
def band (c e z : R) : Prop := c-e ≤ z ∧ z ≤ c+e

theorem polar (v : Coordinates R) (a b : R) :
    (a+b)*(a*sq v 1 0 + b*sq v 0 1) - sq v a b = a*b*sq v 1 (-1) := by
  induction v with
  | nil => simp [sq]; grind
  | cons z v ih =>
    unfold sq at *
    simp only [List.map_cons,List.sum_cons]
    grind

/-- The only upper bounds needed are on the endpoint readings, and the
only lower bound needed is on the reading at the convex combination. -/
theorem weighted {v : Coordinates R} {x y c e a b : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1)
    (left : value v x y 1 0 ≤ c+e)
    (right : value v x y 0 1 ≤ c+e)
    (center : c-e ≤ value v x y a b) :
    a*b*sq v 1 (-1) ≤ 2*e := by
  have l := OrderedRing.mul_le_mul_of_nonneg_left left ha
  have r := OrderedRing.mul_le_mul_of_nonneg_left right hb
  have p := polar v a b
  rw [sum] at p
  have z : a*(c+e)+b*(c+e) = c+e := by
    calc
      _ = (a+b)*(c+e) := by grind
      _ = _ := by rw [sum]; grind
  unfold value at l r center
  grind

theorem midpoint {v : Coordinates R} {x y c e : R}
    (left : band c e (value v x y 1 0))
    (right : band c e (value v x y 0 1))
    (mid : band c e (value v x y (1/2) (1/2))) :
    sq v 1 (-1) ≤ 8*e := by
  have := weighted (by grind) (by grind) (by grind) left.2 right.2 mid.1
  grind

/-- Endpoints (+2) and (−2) have value 4, their midpoint 0.
All are within 2 of the common reference 2. Separation squared is 16. -/
theorem sharp (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] :
    ∃ (v : Coordinates R) (c e : R), 0 < e ∧
      band c e (value v 0 0 1 0) ∧ band c e (value v 0 0 0 1) ∧
      band c e (value v 0 0 (1/2) (1/2)) ∧ sq v 1 (-1) = 8*e := by
  refine ⟨[(2,-2)], 2, 2, ?_⟩
  simp only [band,value,sq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  grind


theorem exact_points {v : Coordinates R} {x y c : R}
    (left : value v x y 1 0 = c)
    (right : value v x y 0 1 = c)
    (mid : value v x y (1/2) (1/2) = c) : ∀ p ∈ v, p.1 = p.2 := by
  have z : sq v 1 (-1) ≤ 8*0 :=
    midpoint (c:=c) (x:=x) (y:=y) (by unfold band; grind)
      (by unfold band; grind) (by unfold band; grind)
  have nn : ∀ w : Coordinates R, 0 ≤ sq w 1 (-1) := by
    intro w
    induction w with
    | nil => simp [sq]
    | cons p w ih =>
      have : 0 ≤ (1*p.1 + (-1)*p.2)^2 := OrderedRing.sq_nonneg
      simp only [sq,List.map_cons,List.sum_cons] at ih ⊢
      grind
  clear left right mid
  induction v with
  | nil => simp
  | cons p v ih =>
    have h : 0 ≤ (1*p.1 + (-1)*p.2)^2 := OrderedRing.sq_nonneg
    have z' : (1*p.1 + (-1)*p.2)^2 + sq v 1 (-1) ≤ 8*0 := by
      simpa only [sq,List.map_cons,List.sum_cons] using z
    have := nn v
    have tail := ih (by grind)
    have head : p.1 = p.2 := by
      by_cases h0 : 1*p.1 + (-1)*p.2 = 0
      · grind
      have := OrderedRing.sq_pos h0
      grind
    grind

/-- Affine expansion of any two-variable sum of squares about any center. -/
theorem translate (v : Coordinates R) (x y a b : R) :
    ∃ u w : R, ∀ i j, value v x y (a+i) (b+j) =
      value v x y a b + u*i + w*j + sq v i j := by
  induction v with
  | nil =>
    refine ⟨x,y,fun i j => ?_⟩
    simp only [value,sq,List.map_nil,List.sum_nil]
    grind
  | cons p v ih =>
    obtain ⟨u,w,h⟩ := ih
    refine ⟨u+2*(a*p.1+b*p.2)*p.1, w+2*(a*p.1+b*p.2)*p.2, fun i j => ?_⟩
    have := h i j
    simp only [value,sq,List.map_cons,List.sum_cons] at this ⊢
    grind

structure Offset (R : Type) where
  weight : R
  dx : R
  dy : R

def total (l : List (Offset R)) (f : Offset R → R) : R :=
  (l.map (fun p => p.weight * f p)).sum

/-- A finite convex combination cannot lie in the same error band as its
constituents if all displacements have quadratic energy greater than 2e. -/
theorem hull {v : Coordinates R} {x y a b c e gap : R} (l : List (Offset R))
    (mass : total l (fun _ => 1) = 1)
    (dx : total l Offset.dx = 0) (dy : total l Offset.dy = 0)
    (center : c-e ≤ value v x y a b)
    (supported : ∀ p ∈ l, 0 ≤ p.weight ∧ gap ≤ sq v p.dx p.dy ∧
       value v x y (a+p.dx) (b+p.dy) ≤ c+e) : gap ≤ 2*e := by
  obtain ⟨u,w,h⟩ := translate v x y a b
  suffices total l (fun _ => 1) * gap + u*total l Offset.dx + w*total l Offset.dy
      ≤ total l (fun _ => 1) * (2*e) by
    rw [mass,dx,dy] at this
    grind
  clear mass dx dy
  induction l with
  | nil => simp only [total,List.map_nil,List.sum_nil]; grind
  | cons p l ih =>
    obtain ⟨hp,sep,upper⟩ := supported p (by simp)
    rw [h] at upper
    have one : gap + u*p.dx + w*p.dy ≤ 2*e := by grind
    have term := OrderedRing.mul_le_mul_of_nonneg_left one hp
    have rest := ih (fun q hq => supported q (by simp [hq]))
    simp only [total,List.map_cons,List.sum_cons] at rest ⊢
    grind

#print axioms TraceMix.hull
#print axioms TraceMix.exact_points
#print axioms TraceMix.weighted
#print axioms TraceMix.midpoint
#print axioms TraceMix.sharp
end TraceMix
