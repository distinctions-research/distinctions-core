module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace Honeycomb14

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Edge order is 01, 02, 03, 12, 23, 31. The c's are real edge terms
and the j's are currents. The m's are vertex probability masses. -/
structure Band (K : Type*) [Field K] where
  m0 : K
  m1 : K
  m2 : K
  m3 : K
  u : K
  v : K
  w : K
  x : K
  y : K
  z : K
  p : K
  q : K
  r : K
  s : K
  t : K
  h : K
  b : K
  mass : m0 + m1 + m2 + m3 = 1
  realPart : 2 * (u + v + w + x + y + z) = 3 * b
  e01 : u^2 + p^2 = m0 * m1
  e02 : v^2 + q^2 = m0 * m2
  e03 : w^2 + r^2 = m0 * m3
  e12 : x^2 + s^2 = m1 * m2
  e23 : y^2 + t^2 = m2 * m3
  e31 : z^2 + h^2 = m3 * m1

namespace Band

variable (a : Band K)

def currents : K := a.p^2 + a.q^2 + a.r^2 + a.s^2 + a.t^2 + a.h^2
def masses : K :=
  (a.m0 - 1/4)^2 + (a.m1 - 1/4)^2 + (a.m2 - 1/4)^2 + (a.m3 - 1/4)^2
def cosines : K :=
  (a.u - a.b/4)^2 + (a.v - a.b/4)^2 + (a.w - a.b/4)^2 +
  (a.x - a.b/4)^2 + (a.y - a.b/4)^2 + (a.z - a.b/4)^2
def divergence : K :=
  (a.p+a.q+a.r)^2 + (-a.p+a.s-a.h)^2 + (-a.q-a.s+a.t)^2 + (-a.r-a.t+a.h)^2
/-- Squared Euclidean norm of (2/3) Dᵀ j in the common axes. -/
def slopeSq : K := (4/9) * ((a.p-a.r+a.s+a.t)^2 +
  (-a.q+a.r+a.s+a.h)^2 + (a.p-a.q-a.t-a.h)^2)

theorem currentIdentity : 3*(1-a.b^2) - 8*a.currents = 4*a.masses + 8*a.cosines := by
  have hm := congrArg (fun q : K => q^2) a.mass
  have hb := congrArg (fun q : K => a.b*q) a.realPart
  unfold currents masses cosines
  linarith only [hm, hb, a.mass, a.e01, a.e02, a.e03, a.e12, a.e23, a.e31]

theorem projectionIdentity : 9*a.slopeSq = 16*a.currents - 4*a.divergence := by
  unfold slopeSq currents divergence
  ring

theorem massNN : 0 ≤ a.masses := by
  unfold masses
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)) (sq_nonneg _)

theorem cosNN : 0 ≤ a.cosines := by
  unfold cosines
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
    (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

theorem divNN : 0 ≤ a.divergence := by
  unfold divergence
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg _)) (sq_nonneg _)

theorem currentBound : 8*a.currents ≤ 3*(1-a.b^2) := by
  linarith only [a.currentIdentity, a.massNN, a.cosNN]

theorem slopeBound : 3*a.slopeSq ≤ 2*(1-a.b^2) := by
  linarith only [a.currentBound, a.projectionIdentity, a.divNN]

private theorem splitSquares {x y : K} (zero : x+y^2 = 0) (hx : 0 ≤ x) :
    x = 0 ∧ y = 0 := by
  constructor
  · linarith only [zero, hx, sq_nonneg y]
  · apply sq_eq_zero_iff.mp
    linarith only [zero, hx, sq_nonneg y]

/-- A real trivalent divergence-free current cannot have three equal nonzero magnitudes. -/
theorem oddJunction {x y z a : K} (h : x+y+z=0)
    (hx : x^2=a) (hy : y^2=a) (hz : z^2=a) : a=0 := by
  have he : x+y = -z := by linarith only [h]
  have hs : (x+y)^2 = a := by rw [he, neg_sq, hz]
  have hxy : 2*x*y = -a := by linarith only [hs,hx,hy]
  have hh : 4*a^2=a^2 := by
    calc
      _ = 4*x^2*y^2 := by rw [hx,hy]; ring
      _ = (2*x*y)^2 := by ring
      _ = _ := by rw [hxy, neg_sq]
  apply sq_eq_zero_iff.mp
  linarith only [hh]

theorem strictSlope (inside : a.b^2 < 1) : 3*a.slopeSq < 2*(1-a.b^2) := by
  by_contra! h
  have hm : a.masses=0 := by
    linarith only [h, a.projectionIdentity, a.currentIdentity, a.massNN, a.cosNN, a.divNN]
  have hc : a.cosines=0 := by
    linarith only [h, a.projectionIdentity, a.currentIdentity, a.massNN, a.cosNN, a.divNN]
  have hd : a.divergence=0 := by
    linarith only [h, a.projectionIdentity, a.currentIdentity, a.massNN, a.cosNN, a.divNN]
  unfold masses at hm
  unfold cosines at hc
  unfold divergence at hd
  obtain ⟨hm', m3⟩ := splitSquares hm (by positivity)
  obtain ⟨hm'',m2⟩ := splitSquares hm' (by positivity)
  obtain ⟨hm''',m1⟩ := splitSquares hm'' (by positivity)
  have m0 := sq_eq_zero_iff.mp hm'''
  obtain ⟨hc',_⟩ := splitSquares hc (by positivity)
  obtain ⟨hc'',_⟩ := splitSquares hc' (by positivity)
  obtain ⟨hc''',_⟩ := splitSquares hc'' (by positivity)
  obtain ⟨hc4,w⟩ := splitSquares hc''' (by positivity)
  obtain ⟨hc5,v⟩ := splitSquares hc4 (by positivity)
  have u := sq_eq_zero_iff.mp hc5
  obtain ⟨hd',_⟩ := splitSquares hd (by positivity)
  obtain ⟨hd'',_⟩ := splitSquares hd' (by positivity)
  obtain ⟨hd''',_⟩ := splitSquares hd'' (by positivity)
  have div := sq_eq_zero_iff.mp hd'''
  have hp := a.e01
  have hq := a.e02
  have hr := a.e03
  rw [sub_eq_zero.mp m0, sub_eq_zero.mp m1, sub_eq_zero.mp u] at hp
  rw [sub_eq_zero.mp m0, sub_eq_zero.mp m2, sub_eq_zero.mp v] at hq
  rw [sub_eq_zero.mp m0, sub_eq_zero.mp m3, sub_eq_zero.mp w] at hr
  have bad : (1-a.b^2)/16 = 0 := oddJunction div
    (by linarith only [hp]) (by linarith only [hq]) (by linarith only [hr])
  linarith only [inside, bad]

#print axioms currentIdentity
#print axioms projectionIdentity
#print axioms currentBound
#print axioms slopeBound
#print axioms oddJunction
#print axioms strictSlope

end Band
end Honeycomb14
