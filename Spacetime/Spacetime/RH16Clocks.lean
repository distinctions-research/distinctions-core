module

public import Std

@[expose] public section

namespace ReturnHome.Clocks
open Lean.Grind
set_option maxHeartbeats 1000000
variable {K : Type} [Field K]

/-! r = exp d, b = 1 - dot(u,v)/c². G and H are the two gamma factors.
The interception ratio m obeys G*m = H*r on the later branch. -/
theorem null (G H b r m : K)
    (cosh : 2*b*G*H*r = r^2+1) (later : G*m = H*r) :
    G^2*m^2 - 2*b*G^2*H^2*m + H^2 = 0 := by
  calc
    _ = (G*m)^2 - 2*b*G*H^2*(G*m)+H^2 := by grind
    _ = H^2*(r^2+1-2*b*G*H*r) := by rw [later]; grind
    _ = _ := by rw [cosh]; grind

theorem roots (G H b r m : K) (cosh : 2*b*G*H*r = r^2+1)
    (h : G^2*m^2 - 2*b*G^2*H^2*m + H^2 = 0) :
    (G*m-H*r)*(r*G*m-H) = 0 := by
  calc
    _ = r*((G*m)^2+H^2) - G*m*H*(r^2+1) := by grind
    _ = r*(G^2*m^2 - 2*b*G^2*H^2*m + H^2) := by rw [←cosh]; grind
    _ = _ := by rw [h]; grind

theorem intercept_product (G H r m n : K) (g : G≠0) (h : H≠0)
    (u : G*m=H*r) (v : H*n=G*r) : m*n=r^2 := by
  have e : G*H*(m*n)=G*H*r^2 := by grind
  clear u v
  grind

theorem fraction_product (r m n x y s t : K) (su : s≠0) (tv : t≠0)
    (p : m*n=r^2) (u : x*m*t=s) (v : y*n*s=t) : x*y*r^2=1 := by
  have e : s*t*(x*y*r^2)=s*t := by
    calc
      _ = (x*m*t)*(y*n*s) := by rw [← p]; clear u v p; grind
      _ = _ := by rw [u,v]
  grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing

theorem saturation (x y a : K) (pos : 0 < a)
    (hx : a ≤ x) (hy : a ≤ y) (p : x*y=a^2) :
    x=a ∧ y=a := by
  have := mul_le_mul_of_nonneg_left hy (show 0 ≤ x by grind)
  have := mul_le_mul_of_nonneg_left hx (show 0 ≤ y by grind)
  by_cases lt : a < x
  · have := mul_lt_mul_of_pos_left lt pos
    grind
  by_cases gt : a < y
  · have := mul_lt_mul_of_pos_left gt pos
    grind
  grind

/-- s and t are the useful tick rates in the common chart. -/
theorem frontier (G H r m n x y s t a : K)
    (g : G≠0) (h : H≠0) (su : s≠0) (tv : t≠0)
    (u : G*m=H*r) (v : H*n=G*r) (f : x*m*t=s) (z : y*n*s=t)
    (threshold : a*r=1) (pos : 0<a) (hx : a≤x) (hy : a≤y) :
    x=a ∧ y=a ∧ s*G=t*H := by
  have ip := intercept_product G H r m n g h u v
  have fp := fraction_product r m n x y s t su tv ip f z
  have e : x*y=a^2 := by
    calc
      _ = x*y*(a*r)^2 := by rw [threshold]; grind
      _ = a^2*(x*y*r^2) := by grind
      _ = _ := by rw [fp]; grind
  obtain ⟨ha,hb⟩ := saturation x y a pos hx hy e
  refine ⟨ha,hb,?_⟩
  calc
    _ = a*t*(G*m) := by rw [← f, ha]; grind
    _ = t*H*(a*r) := by rw [u]; grind
    _ = _ := by rw [threshold]; grind

inductive Chain {V : Type} (R : V → V → Prop) : V → V → Prop where
  | self (a : V) : Chain R a a
  | step {a b c : V} : Chain R a b → R b c → Chain R a c

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem connected {V : Type} (R : V → V → Prop) (rate gamma : V → K)
    (edge : ∀ u v, R u v → rate u*gamma u=rate v*gamma v)
    {u v : V} (path : Chain R u v) : rate u*gamma u=rate v*gamma v := by
  induction path with
  | self => rfl
  | step _ h ih => exact ih.trans (edge _ _ h)

#print axioms null
#print axioms roots
#print axioms intercept_product
#print axioms fraction_product
#print axioms saturation
#print axioms frontier
#print axioms connected
end ReturnHome.Clocks
