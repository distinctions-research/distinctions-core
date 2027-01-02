module

public import Std

@[expose] public section

/-!
# Joint delivery. Geometry of two projection tests

Vectors in a complex inner product space use the real part of the inner product.
Only linear combinations with real coefficients are needed.
-/

namespace ReturnHome.Delivery
open Lean.Grind Std
set_option maxHeartbeats 2000000
variable {R V : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A real positive form with just the operations used below. -/
structure Form (V R : Type) [Field R] [LE R] where
  pair : V → V → R
  combo : R → V → R → V → V
  flip : ∀ u v, pair u v = pair v u
  combine : ∀ r u s v w, pair (combo r u s v) w = r*pair u w+s*pair v w
  pos : ∀ v, 0 ≤ pair v v

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem Form.right (G : Form V R) (r : R) (u : V) (s : R) (v w : V) :
    G.pair w (G.combo r u s v) = r*G.pair w u+s*G.pair w v := by
  rw [G.flip, G.combine, G.flip u w, G.flip v w]

theorem Form.square (G : Form V R) (r : R) (u : V) (s : R) (v : V) :
    0 ≤ r^2*G.pair u u+2*r*s*G.pair u v+s^2*G.pair v v := by
  have h := G.pos (G.combo r u s v)
  rw [G.combine,G.right,G.right,G.flip v u] at h
  grind

/-- In the normalized state w, let u = Xw and v = Yw for two anticommuting
self-adjoint contractions. Anticommutation gives the real orthogonality supplied
by cross. This theorem uses only that one vanishing number. -/
theorem anticommuting (G : Form V R) (w u v : V) (a b : R)
    (norm : G.pair w w = 1) (nu : G.pair u u ≤ 1) (nv : G.pair v v ≤ 1)
    (cross : G.pair u v = 0) (ha : G.pair w u = a) (hb : G.pair w v = b) :
    a^2 + b^2 ≤ 1 := by
  have ku := OrderedRing.mul_le_mul_of_nonneg_left nu (OrderedRing.sq_nonneg (a := a))
  have kv := OrderedRing.mul_le_mul_of_nonneg_left nv (OrderedRing.sq_nonneg (a := b))
  have h := G.square 1 w (-1) (G.combo a u b v)
  rw [G.right, G.combine, G.right, G.right, G.flip v u] at h
  rw [norm, cross, ha, hb] at h
  grind

theorem monotone_square (a b : R) (ha : 0 ≤ a) (h : a ≤ b) :
    a^2 ≤ b^2 := by
  have hb : 0 ≤ b := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h ha
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h hb
  grind

/-- At opposite phases, high Bell fidelities force two biases.
The result is the unit disk bound on the two lower estimates of bias. -/
theorem antipodal (G : Form V R) (w u v : V) (e f : R)
    (norm : G.pair w w = 1) (nu : G.pair u u ≤ 1) (nv : G.pair v v ≤ 1)
    (cross : G.pair u v = 0)
    (he : 1-2*e ≤ G.pair w u) (hf : 1-2*f ≤ G.pair w v)
    (eh : 2*e ≤ 1) (fh : 2*f ≤ 1) :
    (1-2*e)^2 + (1-2*f)^2 ≤ 1 := by
  have h := anticommuting G w u v _ _ norm nu nv cross rfl rfl
  have h1 := monotone_square _ _ (by grind) he
  have h2 := monotone_square _ _ (by grind) hf
  grind

/-- If both Bell errors are at most z ≤ 1/2, then
z ≥ (1−1/√2)/2 in an ordered field containing the indicated root. -/
theorem equal_threshold (e f z r : R) (ne : e ≤ z) (nf : f ≤ z) (hz : 2*z ≤ 1)
    (hr : 2*r^2 = 1) (rn : 0 ≤ r)
    (h : (1-2*e)^2 + (1-2*f)^2 ≤ 1) : 1 ≤ 2*z + r := by
  have h1 := monotone_square (1-2*z) (1-2*e) (by grind) (by grind)
  have h2 := monotone_square (1-2*z) (1-2*f) (by grind) (by grind)
  by_cases h3 : 1 ≤ 2*z+r
  · exact h3
  · have hx : 0 < (1-2*z)-r := by grind
    have hy : 0 < (1-2*z)+r := by grind
    have hn := OrderedRing.mul_pos hx hy
    grind

theorem unsquare (x b : R) (hb : 0 ≤ b) (h : x^2 ≤ b^2) : x ≤ b := by
  by_cases hx : x ≤ b
  · exact hx
  · have h₁ : 0 < x-b := by grind
    have h₂ : 0 < x+b := by grind
    have h₃ := OrderedRing.mul_pos h₁ h₂
    grind

theorem Form.cauchy (G : Form V R) (u v : V) :
    (G.pair u v)^2 ≤ G.pair u u * G.pair v v := by
  by_cases h : (G.pair u v)^2 ≤ G.pair u u * G.pair v v
  · exact h
  · have hgap : 0 < (G.pair u v)^2 - G.pair u u * G.pair v v := by grind
    have nu := G.pos u
    have nv := G.pos v
    by_cases hn : G.pair u u = 0
    · have hx := G.square (-(G.pair v v + 1)) u (G.pair u v) v
      rw [hn] at hx hgap
      have hmul := OrderedRing.mul_nonneg nv (OrderedRing.sq_nonneg (a := G.pair u v))
      grind
    · have hx := G.square (-(G.pair u v)) u (G.pair u u) v
      have hp : 0 < G.pair u u := by grind
      have hmul := OrderedRing.mul_pos hp hgap
      grind

/-- w purifies the joint delivery, and u,v are its normalized projections, with
real overlaps a and b. c,d are the nonnegative square roots of the two errors.
The hypothesis overlap is the maximal scalar product of the projection ranges.
The conclusion is the cosine inequality for the sum of the two error angles. -/
theorem frontier (G : Form V R) (w u v : V) (a b c d t : R)
    (norm : G.pair w w = 1) (nu : G.pair u u = 1) (nv : G.pair v v = 1)
    (ha : G.pair w u = a) (hb : G.pair w v = b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ac : a^2+c^2 = 1) (bd : b^2+d^2 = 1)
    (overlap : G.pair u v ≤ t) : a*b-c*d ≤ t := by
  let x := G.combo 1 u (-a) w
  let y := G.combo 1 v (-b) w
  have xx : G.pair x x = c^2 := by
    unfold x
    rw [G.combine,G.right,G.right,G.flip u w,ha,nu,norm]
    grind
  have yy : G.pair y y = d^2 := by
    unfold y
    rw [G.combine,G.right,G.right,G.flip v w,hb,nv,norm]
    grind
  have xy : G.pair x y = G.pair u v - a*b := by
    unfold x y
    rw [G.combine,G.right,G.right,G.flip u w,ha,hb,norm]
    grind
  have h := G.cauchy x y
  rw [xx,yy,xy] at h
  have t₁ : (a*b-G.pair u v)^2 ≤ (c*d)^2 := by grind
  have t₂ := unsquare _ _ (OrderedRing.mul_nonneg hc hd) t₁
  grind


/-- If u,v are the two late Bell projections of a single unit vector w,
and the cross-range overlap is at most r in the arithmetic mean bound,
the sum of their two squared norms is at most 1+r. -/
theorem average_projection (G : Form V R) (w u v : V) (r : R) (hr : 0 ≤ r)
    (nw : G.pair w w = 1)
    (hu : G.pair w u = G.pair u u) (hv : G.pair w v = G.pair v v)
    (overlap : 2 * G.pair u v ≤ r*(G.pair u u + G.pair v v)) :
    G.pair u u + G.pair v v ≤ 1 + r := by
  have h := G.cauchy w (G.combo 1 u 1 v)
  rw [G.right, G.combine, G.right, G.right, G.flip v u,nw,hu,hv] at h
  have hk : (G.pair u u + G.pair v v)^2 ≤
      (1+r)*(G.pair u u + G.pair v v) := by grind
  have hu' := G.pos u
  have hv' := G.pos v
  by_cases hf : G.pair u u+G.pair v v ≤ 1+r
  · exact hf
  · have hp : 0 < G.pair u u + G.pair v v := by grind
    have hd : 0 < G.pair u u + G.pair v v - (1+r) := by grind
    have hx := OrderedRing.mul_pos hp hd
    grind

/-- In the two Bell tests, x and y stand for the unit images in the two
ranges. z is the projection of x into the range of y. The expectation for z
is half the sum from average_projection, an explicit hypothesis. -/
theorem bell_overlap {U : Type} (G : Form V R) (K : Form U R)
    (w u v : V) (x y z : U) (r t : R) (hr : 0 ≤ r)
    (nw : G.pair w w = 1)
    (hu : G.pair w u = G.pair u u) (hv : G.pair w v = G.pair v v)
    (overlap : 2 * G.pair u v ≤ r*(G.pair u u + G.pair v v))
    (ny : K.pair y y = 1)
    (acts : K.pair x y = K.pair z y)
    (average : 2 * K.pair z z = G.pair u u + G.pair v v)
    (half_angle : 2*t^2 = 1+r) (ht : 0 ≤ t) :
    K.pair x y ≤ t := by
  have h := average_projection G w u v r hr nw hu hv overlap
  have hc := K.cauchy z y
  rw [ny] at hc
  rw [acts]
  apply unsquare _ t ht
  grind

#print axioms anticommuting
#print axioms antipodal
#print axioms equal_threshold
#print axioms Form.cauchy
#print axioms frontier
#print axioms average_projection
#print axioms bell_overlap
end ReturnHome.Delivery
