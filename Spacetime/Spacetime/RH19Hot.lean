module

public import Std

@[expose] public section

/-! RH19. The real spectral reduction of two short-time position tests. -/
namespace ReturnHome19.Hot
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1000000
section Main
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
structure Data (K : Type) [CommRing K] [LE K] where
  p : K
  z : K
  a : K
  b : K
  c : K
  e : K
  nonneg : 0 ≤ z ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e
  total : z+a+b+c=1
  law : 2*p-1=z^2+a^2+b^2+c^2-2*e

variable (s : Data K)

theorem purity : 1-s.p=s.z*(1-s.z)+s.a*s.b+s.b*s.c+s.c*s.a+s.e := by
  have := s.law
  have h : s.a+s.b+s.c=1-s.z := by have := s.total; grind
  have : (s.a+s.b+s.c)^2=(1-s.z)^2 := by rw [h]
  have eq2 : 2*(1-s.p) = 2*(s.z*(1-s.z)+s.a*s.b+s.b*s.c+s.c*s.a+s.e) := by grind
  grind

theorem boundary : s.z*(1-s.z) ≤ 1-s.p := by
  obtain ⟨_,ha,hb,hc,he⟩ := s.nonneg
  have := mul_nonneg ha hb
  have := mul_nonneg hb hc
  have := mul_nonneg hc ha
  have := purity s
  grind

theorem endpoint (h : s.p=1) : s.z=0 ∨ s.z=1 := by
  have : 0 ≤ 1-s.z := by have := s.total; have := s.nonneg; grind
  have := mul_nonneg s.nonneg.1 this
  have := boundary s
  have he : s.z*(1-s.z)=0 := by grind
  by_cases h0 : s.z=0
  · exact Or.inl h0
  by_cases h1 : s.z=1
  · exact Or.inr h1
  have := mul_pos (show 0 < s.z by have := s.nonneg; grind) (show 0 < 1-s.z by grind)
  grind

theorem rounding (f : K) (hz : s.z ≤ f) (ha : s.a ≤ f)
    (hb : s.b ≤ f) (hc : s.c ≤ f) : 2*(1-f) ≤ 4*(1-s.p) := by
  obtain ⟨u,v,w,x,_⟩ := s.nonneg
  have := mul_nonneg u (show 0 ≤ f-s.z by grind)
  have := mul_nonneg v (show 0 ≤ f-s.a by grind)
  have := mul_nonneg w (show 0 ≤ f-s.b by grind)
  have := mul_nonneg x (show 0 ≤ f-s.c by grind)
  have : f*(s.z+s.a+s.b+s.c)=f := by rw [s.total];grind
  have := s.law
  grind

theorem threshold (hp : 3 < 4*s.p) (hz : 2*s.z ≤ 1) :
    1 < 2*s.a ∨ 1 < 2*s.b ∨ 1 < 2*s.c := by
  obtain ⟨u,v,w,x,_⟩ := s.nonneg
  apply Classical.byContradiction
  intro h
  have := mul_nonneg u (show 0 ≤ 1-2*s.z by grind)
  have := mul_nonneg v (show 0 ≤ 1-2*s.a by grind)
  have := mul_nonneg w (show 0 ≤ 1-2*s.b by grind)
  have := mul_nonneg x (show 0 ≤ 1-2*s.c by grind)
  have := s.total
  have := s.law
  grind

theorem selectSame (hz : 1 ≤ 2*s.z) :
    s.a ≤ s.z ∧ s.b ≤ s.z ∧ s.c ≤ s.z := by
  have := s.total
  have := s.nonneg
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sharp (z p : K) (h : 2*z=1) (b : 1-p=z*(1-z)) :
    2*(1-z)=4*(1-p) := by grind

theorem signedError (f : K) (v : s.a=f ∨ s.b=f ∨ s.c=f) :
    s.z+f ≤ 1 ∧ -(s.z+f-1)+(s.z-f+1)=2*(1-f) := by
  have := s.total
  have := s.nonneg
  grind

end Main
#print axioms purity
#print axioms boundary
#print axioms endpoint
#print axioms rounding
#print axioms threshold
#print axioms selectSame
#print axioms sharp
#print axioms signedError
end ReturnHome19.Hot
