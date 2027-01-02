module

public import Std

@[expose] public section

/-! ReturnHome XX. Finite algebra behind the role exchange
and rates in Lorentz.md, section 6. -/
namespace ReturnHome20.Lorentz
open Lean.Grind
set_option maxHeartbeats 500000
section Algebra
variable {K : Type} [CommRing K]

/-- A scalar return imposes complementary squared singular values
in the right-singular basis. -/
theorem complement (a b c d u : K)
    (h : a+c=u) (k : b+d=u) (s : a+b=c+d)
    (noTwo : ∀ x : K, 2*x=0 → x=0) :
    c=b ∧ d=a ∧ u=a+b := by
  have hc := noTwo (c-b) (by grind)
  grind

/-- Diagonal entries vanish when the two eigenvalues differ and
the two singular operators exchange their diagonal entries. -/
theorem offDiagonal (a b x y : K) (h : a ≠ b)
    (hx : b*x=x*a) (hy : a*y=y*b)
    (nz : ∀ s t : K, s*t=0 → s=0 ∨ t=0) :
    x=0 ∧ y=0 := by
  have ex := nz (a-b) x (by grind)
  have ey := nz (a-b) y (by grind)
  grind

theorem scalarSquare (a b x y : K) :
    b*(a*x)=a*b*x ∧ a*(b*y)=a*b*y := by grind

/-- Fourier variable and its inverse z,w. The factor 1/4 is cleared. -/
theorem spectrum (a b z w : K) (hw : z*w=1) :
    (b*z+a*w)*(a*z+b*w)=a^2+b^2+a*b*(z^2+w^2) := by
  have ha : a^2*(z*w)=a^2 := by rw [hw]; grind
  have hb : b^2*(z*w)=b^2 := by rw [hw]; grind
  grind

theorem speedSquare (a b x : K) :
    b^2*(a^2+b^2+2*a*b*x)-a^2*b^2*(1-x^2)=b^2*(a*x+b)^2 := by
  grind

theorem attained (a b x : K) (h : a*x+b=0) :
    b^2*(a^2+b^2+2*a*b*x)=a^2*b^2*(1-x^2) := by
  have h1 := speedSquare a b x
  rw [h] at h1
  grind

end Algebra
section Order
open OrderedRing
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem speedBound (a b x : K) :
    a^2*b^2*(1-x^2) ≤ b^2*(a^2+b^2+2*a*b*x) := by
  have hs : 0 ≤ (b*(a*x+b))^2 := by
    by_cases ha : 0 ≤ b*(a*x+b)
    · have := mul_nonneg ha ha; grind
    · have hn : 0 ≤ -(b*(a*x+b)) := by grind
      have := mul_nonneg hn hn; grind
  grind

theorem allSlots (a b x : K) (ha : 0<a) (hb : 0<b) (hc : b<a)
    (h : 2*a*x=a+b) : 1<2*x ∧ x<1 := by
  constructor
  · by_cases h0 : 1<2*x
    · exact h0
    · have := mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ 1-2*x by grind)
      grind
  · by_cases h0 : x<1
    · exact h0
    · have := mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ x-1 by grind)
      grind
end Order

#print axioms complement
#print axioms offDiagonal
#print axioms scalarSquare
#print axioms spectrum
#print axioms speedSquare
#print axioms attained
#print axioms speedBound
#print axioms allSlots
end ReturnHome20.Lorentz
