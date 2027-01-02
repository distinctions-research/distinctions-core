module

public import Std

@[expose] public section

/-! ReturnHome XXIII · Matched local identities for mobile/Mobile.md.
Thermodynamic limits, operator identities and the multiple-cut argument are written proofs. -/

namespace ReturnHome23.Mobile
open Lean.Grind

/-- Crossing flips both the grade and opposite-rank prefix parity. -/
theorem crossingGauge (d l interior : Bool) :
    xor (xor d interior) (xor l interior) = xor d l := by
  cases d <;> cases l <;> cases interior <;> decide

/-- A crossing and its reverse restore both incoming grades. -/
def cross (ab : Bool × Bool) : Bool × Bool := (!ab.1, !ab.2)

theorem crossRetracts (ab : Bool × Bool) : cross (cross ab) = ab := by
  simp [cross]

/-- A move first removes the arriving frame and sets the outgoing frame. -/
theorem transported {α : Type} (a b c binv : α → α)
    (h : ∀ x, binv (b x) = x) (x : α) :
    c (binv (b (a x))) = c (a x) := by rw [h]

/-- Counting two changes per entering and leaving cycle. -/
theorem evenOddVisits (a b : Nat) :
    a ≤ b → 2*((b-a)/2) ≤ b-a ∧ b-a ≤ 2*((b-a)/2)+1 := by omega

/-- Between separated diagnostics, the rank difference must change. -/
theorem disjointCounts (m n b a : Int)
    (h₁ : m.natAbs ≤ b) (h₂ : a ≤ n.natAbs) :
    a-b ≤ (n-m).natAbs := by omega

/-- Squared modulus of each scalar determinant factor. -/
theorem determinantFactor {R : Type} [CommRing R] (p x y : R)
    (h : x^2+y^2=1) :
    (1-p+p*x)^2+(p*y)^2=1-p*(1-p)*((1-x)^2+y^2) := by
  have h' : p*(x^2+y^2)=p := by rw [h]; grind
  grind

/-- Crossing the ordered pair twice reaches either side of coincidence. -/
def unfoldSite (x y : Nat) : Nat × Nat × Nat :=
  if x < y then (0,x,y) else if y < x then (2,y,x) else (1,x,x)

def foldSite (z : Nat × Nat × Nat) : Nat × Nat :=
  if z.1 = 2 then (z.2.2,z.2.1) else (z.2.1,z.2.2)

theorem pairCoordinates (x y : Nat) :
    foldSite (unfoldSite x y) = (x,y) := by
  unfold unfoldSite
  split
  · simp [foldSite]
  · split
    · simp [foldSite]
    · have e : x = y := by omega
      simp [foldSite, e]

#print axioms crossingGauge
#print axioms crossRetracts
#print axioms transported
#print axioms evenOddVisits
#print axioms disjointCounts
#print axioms determinantFactor
#print axioms pairCoordinates
end ReturnHome23.Mobile
