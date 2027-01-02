module

public import Std

@[expose] public section

namespace ReturnHome.Leakage
open Lean.Grind
set_option maxHeartbeats 1000000

section Ring
variable {K : Type} [CommRing K]

/-- Three occupied-neighbor pairs with a shared comparison. Relabel the
two alternatives at either end to obtain any spanning tree of K₂,₂. -/
theorem three_pairs (a b c d : K) (u : a+c=0) (v : a+d=0) (w : b+c=0) :
    a=b ∧ c=d ∧ c = -a ∧ b+d=0 := by grind

/-- The same cancellation with one freely chosen job, in local frames.
The maps need not be assumed scalar. -/
theorem common_job {W I : Type} (a b c d : W → I → K)
    (u : ∀ w i, a w i + c w i = 0)
    (v : ∀ w i, a w i + d w i = 0)
    (t : ∀ w i, b w i + c w i = 0) :
    a=b ∧ c=d ∧ ∀ w i, c w i = -a w i := by
  have eq := fun w i => three_pairs _ _ _ _ (u w i) (v w i) (t w i)
  exact ⟨funext (fun w => funext (fun i => (eq w i).1)),
         funext (fun w => funext (fun i => (eq w i).2.1)),
         fun w i => (eq w i).2.2.1⟩

theorem independent_jobs {W I : Type} (z : W) (a c : W → I → K)
    (az : ∀ i, a z i=0) (cz : ∀ i, c z i=0)
    (u : ∀ w x i, a w i + c x i = 0) :
    (∀ w i, a w i=0) ∧ (∀ w i, c w i=0) := by
  constructor
  · intro w i
    have := u w z i
    rw [cz] at this
    grind
  · intro w i
    have := u z w i
    rw [az] at this
    grind

/-- Equal-weight occupations have equal three-way means exactly. -/
theorem occupied (a b c d e f : K)
    (x : a+b+c = 1) (y : d+e+f=1) : (a+b+c)-(d+e+f)=0 := by grind

/-- Scalar part of the incidence square on point inputs. -/
theorem equal_trios (x x₁ x₂ x₃ x₄ x₅ x₆ c t : K)
    (h : 3*c=1)
    (a : t = x - c*(c*(x+x₁+x₂)+c*(x+x₃+x₄)+c*(x+x₅+x₆))) :
    9*t=6*x-(x₁+x₂+x₃+x₄+x₅+x₆) := by grind

/-- Support cancellation along an unused port acts on entire rows of
the square root of a mixed density matrix. -/
theorem proportional {I : Type} (a b u : K) (x y : I → K)
    (inv : u*a=1) (leak : ∀ i, a*x i+b*y i=0) :
    x=fun i => (-u*b)*y i := by
  funext i
  have := leak i
  grind
end Ring

section Cancel
variable {K : Type} [Field K]

theorem second_order (a b d e : K) (nz : a≠0)
    (first : a+b=0) (second : a*d+b*e=0) : d=e := by grind

theorem magnitudes (a b c r : K) (nz : a≠0) (nb : b≠0)
    (h : r^2*c=a*b) : r≠0 := by grind

theorem one_intersection (x : K) (s t : K) (hs : s^2=1) (ht : t^2=1)
    (h : s*t*x=0) : x=0 := by grind
end Cancel

section Depart
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
open OrderedRing

/-- Compare a row at the maximum and one at the minimum. The first
two neighbors of the maximum occur with it in a triangle. -/
theorem extrema (lo hi a b c d x y z w : K)
    (p : 0<lo) (r : lo≤hi)
    (ha : lo≤a) (hb : lo≤b) (hc : lo≤c) (hd : lo≤d)
    (hx : x≤hi) (hy : y≤hi) (hz : z≤hi) (hw : w≤hi)
    (same : hi*(a+b+c+d)=lo*(x+y+z+w)) :
    a=lo ∧ b=lo ∧ hi*(a+b+c+d)=4*lo*hi := by
  have m := mul_le_mul_of_nonneg_left
    (show x+y+z+w ≤ 4*hi by grind) (show 0≤lo by grind)
  have n := mul_le_mul_of_nonneg_left
    (show 4*lo ≤ a+b+c+d by grind) (show 0≤hi by grind)
  by_cases neq : 4*lo < a+b+c+d
  · have := mul_lt_mul_of_pos_left neq (show 0<hi by grind)
    grind
  grind

theorem triangle (lo hi a b c d x y z w j k : K)
    (p : 0<lo) (r : lo≤hi)
    (ha : lo≤a) (hb : lo≤b) (hc : lo≤c) (hd : lo≤d)
    (hx : x≤hi) (hy : y≤hi) (hz : z≤hi) (hw : w≤hi)
    (hj : j≤hi) (hk : k≤hi)
    (same : hi*(a+b+c+d)=lo*(x+y+z+w))
    (adjacent : hi*(a+b+c+d)=a*(hi+b+j+k)) :
    lo=hi := by
  obtain ⟨e,f,g⟩ := extrema _ _ _ _ _ _ _ _ _ _ p r ha hb hc hd hx hy hz hw same
  rw [g,e,f] at adjacent
  by_cases q : lo < hi
  · have := mul_lt_mul_of_pos_left (show hi+lo+j+k < 4*hi by grind) p
    grind
  grind
end Depart

#print axioms three_pairs
#print axioms common_job
#print axioms independent_jobs
#print axioms occupied
#print axioms equal_trios
#print axioms proportional
#print axioms second_order
#print axioms magnitudes
#print axioms one_intersection
#print axioms extrema
#print axioms triangle
end ReturnHome.Leakage
