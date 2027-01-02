module

public import Std

@[expose] public section

/-!
# ReturnHome XIII. Cost of a common correction at two elapsed angles

The scalar calculations use any linearly ordered field. s models either sign
of sqrt(3). All equations and inequalities are given with cleared denominators.
-/

namespace ReturnHome.Prices
open Lean.Grind Std

set_option maxHeartbeats 1000000

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The projection of a disk element onto the bisector of the two test rays. -/
theorem disk (a b s : R) (unit : a^2 + b^2 ≤ 1) (hs : s^2 = 3) :
    a + s*b ≤ 2 := by
  have hn := OrderedRing.sq_nonneg (a := 2*a-1)
  have hm := OrderedRing.sq_nonneg (a := 2*b-s)
  grind

/-- e and f bound errors at zero and at the signed angle 2π/3.
They may come from the same pilot program or a common estimate. -/
theorem hot_sum (a b s e f : R) (unit : a^2 + b^2 ≤ 1) (hs : s^2 = 3)
    (he : 1-a ≤ 2*e) (hf : 2+a-s*b ≤ 4*f) :
    1 ≤ 2*(e+f) := by
  have := disk a b s unit hs
  grind

theorem hot_price (a b s e f : R) (unit : a^2 + b^2 ≤ 1) (hs : s^2 = 3)
    (he : 1-a ≤ 2*e) (hf : 2+a-s*b ≤ 4*f) :
    1 ≤ 4*e ∨ 1 ≤ 4*f := by
  have := hot_sum a b s e f unit hs he hf
  grind

/-- At the midpoint the unit circle and the two cost inequalities are tight. -/
theorem midpoint (a b s e : R) (hs : s^2 = 3) (ha : 2*a = 1)
    (hb : 2*b = s) (he : 4*e = 1) :
    a^2 + b^2 = 1 ∧ 1-a = 2*e ∧ 2+a-s*b = 4*e := by
  grind

/-- A point of a coupling of the two estimation experiments.
The errors at that point are conditional losses. -/
structure Atom (R : Type) where
  mass : R
  live : Bool
  same : Bool
  first : R
  second : R

def Valid (x : Atom R) : Prop :=
  0 ≤ x.mass ∧ 0 ≤ x.first ∧ 0 ≤ x.second ∧
  (x.live = true → x.same = true →
   ∃ a b s : R, a^2+b^2 ≤ 1 ∧ s^2=3 ∧
       1-a ≤ 2*x.first ∧ 2+a-s*b ≤ 4*x.second)

def active (x : Atom R) := if x.live then x.mass else 0
def lost (x : Atom R) := if x.same then 0 else x.mass
def fee (x : Atom R) := x.mass * (x.first+x.second)

theorem atom_bound (x : Atom R) (hx : Valid x) :
    active x - lost x ≤ 2 * fee x := by
  obtain ⟨hm, he, hf, hh⟩ := hx
  have hsum : 0 ≤ x.first+x.second := by grind
  have hnonneg : 0 ≤ fee x := OrderedRing.mul_nonneg hm hsum
  unfold active lost
  cases hl : x.live <;> cases hs : x.same
  · simp only [Bool.false_eq_true, ↓reduceIte]; grind
  · simp only [Bool.false_eq_true, ↓reduceIte]; grind
  · simp only [Bool.false_eq_true, ↓reduceIte]; grind
  · simp only [↓reduceIte]
    obtain ⟨a,b,s,h1,h2,h3,h4⟩ := hh hl hs
    have h := hot_sum a b s x.first x.second h1 h2 h3 h4
    have hw := OrderedRing.mul_le_mul_of_nonneg_left h hm
    unfold fee
    grind

def total (g : Atom R → R) : List (Atom R) → R
  | [] => 0
  | x::xs => g x + total g xs

theorem aggregate (xs : List (Atom R)) (ok : ∀ x ∈ xs, Valid x) :
    total active xs - total lost xs ≤ 2 * total fee xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    have h := atom_bound x (ok x (by simp))
    have ht := ih (by intro y hy; exact ok y (by simp [hy]))
    simp only [total]
    grind

/-- Active fraction p, mismatch probability at most d, total error at most e+f.
The coupling and its decoder loss hypotheses are premises, not inferred. -/
theorem pilot_price (xs : List (Atom R)) (ok : ∀ x ∈ xs, Valid x)
    (p d e f : R) (hp : p ≤ total active xs)
    (hd : total lost xs ≤ d) (hef : total fee xs ≤ e+f) :
    p-d ≤ 2*(e+f) ∧ (p-d ≤ 4*e ∨ p-d ≤ 4*f) := by
  have h := aggregate xs ok
  grind

theorem fully_hot (xs : List (Atom R)) (ok : ∀ x ∈ xs, Valid x)
    (e f : R) (hp : 1 = 2 * total active xs)
    (hd : total lost xs = 0) (hef : total fee xs ≤ e+f) :
    1 ≤ 8*e ∨ 1 ≤ 8*f := by
  have h := aggregate xs ok
  grind

#print axioms disk
#print axioms hot_sum
#print axioms hot_price
#print axioms midpoint
#print axioms atom_bound
#print axioms aggregate
#print axioms pilot_price
#print axioms fully_hot

end ReturnHome.Prices
