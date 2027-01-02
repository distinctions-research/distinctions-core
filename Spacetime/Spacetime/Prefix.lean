module

public import Std

@[expose] public section

/-!
The two-coordinate obstruction for a finite dock. Coordinates may already
be multiplied by a common positive denominator. They need not be energies.
-/
namespace Prefix

/-- Supply through head position n. -/
def Supply (f : Nat → Rat) : Prop := ∀ i j, i ≤ j → f i ≤ f j

def Fits (f : Nat → Rat) (B : Rat) (n : Nat) (out : Rat) : Prop :=
  out ≤ f n + B ∧ f n ≤ out + B

/-- Two completed histories start at the same position. Potentials assigned
to newly encountered modes need not coincide in the two hypothetical logs.
A large increase in one payout requires a longer prefix. -/
theorem cannot_cross {q p : Nat → Rat} {i j : Nat} {B x y z w : Rat}
    (mq : Supply q) (mp : Supply p)
    (a : Fits q B i x) (b : Fits p B i y)
    (c : Fits q B j z) (d : Fits p B j w)
    (up : z + (B+B) < x) (down : y + (B+B) < w) : False := by
  unfold Fits at *
  rcases Nat.le_total i j with h | h
  · have := mq _ _ h
    grind
  · have := mp _ _ h
    grind

/-- With a common potential of oscillation B, the sharper cutoff is B. -/
theorem two_trials {q p : Nat → Rat} {i j : Nat} {B x y a b c d u v : Rat}
    (mq : Supply q) (mp : Supply p)
    (qi : q i + u = x + a) (pi : p i + v = b)
    (qj : q j + u = c) (pj : p j + v = y + d)
    (boundQ : c ≤ a+B) (boundP : b ≤ d+B)
    (hx : B < x) (hy : B < y) : False := by
  rcases Nat.le_total i j with h | h
  · have := mq _ _ h
    grind
  · have := mp _ _ h
    grind

/-- Deterministic challenge. The first coordinate at an inspected prefix
already exceeds all hidden capacity. A sufficiently large pure payment in
the other coordinate is then impossible, even for an offline scheduler. -/
theorem challenge {q p : Nat → Rat} {k n : Nat} {B L payout : Rat}
    (mq : Supply q) (mp : Supply p) (heavy : B < q k)
    (pivot : q k + p k ≤ B+B+L) (amount : B+B+L < payout)
    (a : Fits q B n 0) (b : Fits p B n payout) : False := by
  unfold Fits at *
  rcases Nat.le_total k n with h | h
  · have := mq _ _ h
    grind
  · have := mp _ _ h
    grind

/-- The same intersection bound with nonzero total defects. -/
theorem defect {q p : Nat → Rat} {i j : Nat} {B x y a b c d u v E F : Rat}
    (mq : Supply q) (mp : Supply p)
    (qi : x+a ≤ q i+u+E) (pi : p i+v ≤ b+E)
    (qj : q j+u ≤ c+F) (pj : y+d ≤ p j+v+F)
    (boundQ : c ≤ a+B) (boundP : b ≤ d+B) :
    x ≤ B+E+F ∨ y ≤ B+E+F := by
  rcases Nat.le_total i j with h | h
  · have := mq _ _ h
    left
    grind
  · have := mp _ _ h
    right
    grind

/-- A bound on the oscillation of a hidden potential along a finite walk. -/
theorem across {V : Nat → Rat} {L : Rat} {len : Nat}
    (step : ∀ t, t < len → V (t+1) ≤ V t + L) :
    V len ≤ V 0 + len * L := by
  induction len with
  | zero => grind
  | succ n ih =>
    have a := ih (fun t ht => step t (by omega))
    have b := step n (by omega)
    grind

/-- Distinct demands reaching one identical (head,mode) endpoint give a
nonzero two-coordinate relation. All surviving readings have zero minor. -/
theorem minor {a b x y u v : Rat} (ne : a ≠ 0 ∨ b ≠ 0)
    (left : a*x+b*y=0) (right : a*u+b*v=0) : x*v=y*u := by
  have fa : a * (x*v-y*u) = 0 := by
    calc
      _ = (a*x+b*y)*v - (a*u+b*v)*y := by grind
      _ = 0 := by rw [left,right]; grind
  have fb : b * (x*v-y*u) = 0 := by
    calc
      _ = (a*u+b*v)*x - (a*x+b*y)*u := by grind
      _ = 0 := by rw [left,right]; grind
  rcases ne with h | h <;> grind

theorem common {X : Type} (e h : X → Rat) (i : X) (ne : e i ≠ 0)
    (hit : ∀ j, ∃ a b : Rat, (a ≠ 0 ∨ b ≠ 0) ∧
      a*e i + b*e j = 0 ∧ a*h i + b*h j = 0) :
    ∀ j, h j = (h i / e i) * e j := by
  intro j
  obtain ⟨a,b,diff,l,r⟩ := hit j
  have eq := minor diff l r
  grind

#print axioms Prefix.common
#print axioms Prefix.across
#print axioms Prefix.defect
#print axioms Prefix.challenge
#print axioms Prefix.cannot_cross
#print axioms Prefix.two_trials
end Prefix
