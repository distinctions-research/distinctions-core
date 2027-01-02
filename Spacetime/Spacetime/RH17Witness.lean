module

public import Std

@[expose] public section

namespace ReturnHome17.Witness
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1000000

variable {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

theorem compare (x y : K) (pos : 0 ≤ y) (lt : x^2 < y^2) : x < y := by
  by_cases h : x < y
  · exact h
  have := mul_nonneg (show 0 ≤ x-y by grind) (show 0 ≤ x+y by grind)
  grind

theorem spectral (l : K) :
    (159601+l)*400-7980^2=160000+400*l ∧
    (159601+l)+400=160001+l := by grind

structure Read (l t r f : K) : Prop where
  det : t^2=160000+400*l
  trace : r^2=160001+l+2*t
  nonneg : 0 ≤ t
  positive : 0 ≤ r
  read : 2*l*f=10000000*(r-401)

def key (l q : K) := (4010000000+2*l*q)^2-10000000^2*(160001+l)
def budget (l : K) := 4*10000000^4*(160000+400*l)

theorem below (l t r f q : K) (h : Read l t r f)
    (hl : 0 < l) (e : (key l q)^2 < budget l) :
    q < f := by
  obtain ⟨a,b,c,d,w⟩ := h
  have j : (2*10000000^2*t)^2 = budget l := by unfold budget; grind
  rw [← j] at e
  have p := compare _ _ (by grind) e
  unfold key at p
  have s : (4010000000+2*l*q)^2 < (10000000*r)^2 := by grind
  have s' := compare _ _ (by grind) s
  by_cases smaller : q < f
  · exact smaller
  have := mul_nonneg (show 0 ≤ l by grind) (show 0 ≤ q-f by grind)
  grind

theorem above (l t r f q : K) (h : Read l t r f)
    (hl : 0 < l) (n : 0 ≤ 4010000000+2*l*q)
    (y : 0 ≤ key l q) (e : budget l < (key l q)^2) :
    f < q := by
  obtain ⟨a,b,c,d,w⟩ := h
  have j : (2*10000000^2*t)^2 = budget l := by unfold budget; grind
  rw [← j] at e
  have p := compare _ _ y e
  unfold key at p
  have s : (10000000*r)^2 < (4010000000+2*l*q)^2 := by grind
  have s' := compare _ _ n s
  by_cases smaller : f < q
  · exact smaller
  have := mul_nonneg (show 0 ≤ l by grind) (show 0 ≤ f-q by grind)
  grind

theorem first (t r f : K) (h : Read 1 t r f) : 12464 < f ∧ f < 12465 := by
  constructor
  · exact below _ _ _ _ _ h (by grind) (by unfold key budget; grind)
  · exact above _ _ _ _ _ h (by grind) (by grind) (by unfold key; grind)
      (by unfold key budget; grind)

theorem middle (t r f : K) (h : Read 800 t r f) : f < 10776 := by
  exact above _ _ _ _ _ h (by grind) (by grind) (by unfold key; grind)
    (by unfold key budget; grind)

theorem last (t r f : K) (h : Read 160000 t r f) : 5583 < f := by
  exact below _ _ _ _ _ h (by grind) (by unfold key budget; grind)

theorem ratios (a b c u v : K) (ha : 12464 < a) (ha' : a < 12465)
    (hb : b < 10776) (hc : 5583 < c) (hu : a*u=b) (hv : a*v=c) :
    1000*u < 865 ∧ 447 < 1000*v := by
  constructor
  · by_cases done : 1000*u < 865
    · exact done
    have := mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ 1000*u-865 by grind)
    grind
  · by_cases done : 447 < 1000*v
    · exact done
    have := mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ 447-1000*v by grind)
    grind



/-- x and d stand for 1/√(1+B) and 1−x². We allow the convex
weight and x to vary across probes, keeping d fixed. -/
structure One (d l y : K) : Prop where
  trial : ∃ x z t p q w : K,
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ d ∧
    z=1+(l-1)*d ∧ t^2=z ∧ 0 ≤ t ∧
    z*p=1 ∧ (t+x)*q=1+x ∧
    0 ≤ w ∧ w ≤ 1 ∧ y=w*p+(1-w)*q

theorem lower (d y r : K) (hd : 0 < d) (h : d*y=r) (b : 926*d < 1000*r) :
    926 < 1000*y := by
  by_cases done : 926 < 1000*y
  · exact done
  have := mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ 926-1000*y by grind)
  grind

theorem upper (d y r : K) (hd : 0 < d) (h : d*y=r) (b : 1000*r < 391*d) :
    1000*y < 391 := by
  by_cases done : 1000*y < 391
  · exact done
  have := mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ 1000*y-391 by grind)
  grind

theorem small (d y : K) (h : One d 800 y) (low : 10000*d ≤ 1) :
    926 < 1000*y := by
  obtain ⟨x,z,t,p,q,w,hx,ax,dd,hz,ht,nt,hp,hq,hw,aw,hy⟩ := h.trial
  have st : 100*t < 104 := compare _ _ (by grind) (by grind)
  have pt : 0 < t := compare 0 t nt (by grind)
  have a := lower _ _ _ (by grind) hp (by grind)
  have b := lower _ _ _ (by grind) hq (by grind)
  have e := mul_nonneg hw (show 0 ≤ 1000*p-926 by grind)
  have f := mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ 1000*q-926 by grind)
  by_cases pos : 0 < w
  · have g := mul_pos pos (show 0 < 1000*p-926 by grind)
    grind
  · have g : w = 0 := by grind
    rw [g] at hy
    grind

theorem big (d y : K) (h : One d 160000 y) (high : 1 < 10000*d) :
    1000*y < 391 := by
  obtain ⟨x,z,t,p,q,w,hx,ax,dd,hz,ht,nt,hp,hq,hw,aw,hy⟩ := h.trial
  have st : 412 < 100*t := compare _ _ (by grind) (by grind)
  have a := upper _ _ _ (by grind) hp (by grind)
  have b := upper _ _ _ (by grind) hq (by grind)
  have f := mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ 391-1000*q by grind)
  by_cases pos : 0 < w
  · have g := mul_pos pos (show 0 < 391-1000*p by grind)
    grind
  · have g : w = 0 := by grind
    rw [g] at hy
    grind

theorem gap (a b c t r u v x y p q d i j : K)
    (firstRead : Read 1 t r a) (middleRead : Read 800 u v b)
    (lastRead : Read 160000 x y c) (hp : a*p=b) (hq : a*q=c)
    (one : One d 800 i) (two : One d 160000 j) :
    55 < 1000*(i-p) ∨ 55 < 1000*(q-j) := by
  obtain ⟨h,k⟩ := first t r a firstRead
  obtain ⟨s,z⟩ := ratios a b c p q h k (middle u v b middleRead)
    (last x y c lastRead) hp hq
  by_cases low : 10000*d ≤ 1
  · have := small d i one low
    left; grind
  · have := big d j two (by grind)
    right; grind
#print axioms compare
#print axioms spectral
#print axioms below
#print axioms above
#print axioms first
#print axioms middle
#print axioms last
#print axioms ratios
#print axioms lower
#print axioms upper
#print axioms small
#print axioms big
#print axioms gap
end ReturnHome17.Witness
