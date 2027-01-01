module

public import Std

@[expose] public section
/- Exact finite steps. No analytical estimates, physical evolution or probability
   bounds are formalized here. Integer exponents denote rational exponents on
   a common grid. -/
namespace Readers

def distance : List Bool → List Bool → Nat
  | x::xs, y::ys => (if x = y then 0 else 1) + distance xs ys
  | _, _ => 0

def score : List Bool → List Bool → Int
  | x::xs, y::ys => (if x = y then 1 else -1) + score xs ys
  | _, _ => 0

theorem identity (xs ys : List Bool) (same : xs.length = ys.length) :
    score xs ys = (xs.length : Int) - 2*(distance xs ys : Int) := by
  induction xs generalizing ys with
  | nil => simp [score, distance]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have h := ih ys (by simpa using same)
      by_cases eq : x = y
      · simp only [score, distance, ite_eq_left eq, List.length_cons, h]
        omega
      · simp only [score, distance, ite_eq_right eq, List.length_cons, h]
        omega

theorem quarter_distance (xs ys : List Bool) (same : xs.length = ys.length)
    (far : xs.length ≤ 4 * distance xs ys) :
    2*score xs ys ≤ (xs.length : Int) := by
  rw [identity xs ys same]
  omega

theorem eighth_distance (xs ys : List Bool) (same : xs.length = ys.length)
    (far : xs.length ≤ 8 * distance xs ys) :
    4*score xs ys ≤ 3*(xs.length : Int) := by
  rw [identity xs ys same]
  omega

-- Refine the grid by four to leave room for an intermediate exponent.
theorem intermediate (a k d : Nat) (h : 4*a+k < d) :
    ∃ g : Nat, 4*a < g ∧ 4*a+3*g+4*k < 4*d := by
  exact ⟨4*a+1, by omega, by omega⟩

theorem exponent_converse (a k d g : Nat) (h : a < g)
    (hs : a+3*g+k < d) : 4*a+k < d := by omega

-- Numerators after clearing the common squared denominator.
theorem entropy_sum (d p : Int) :
    (2*d*p-p*p)-p*p = 2*p*(d-p) := by
  rw [Int.mul_sub, Int.mul_assoc 2 p d, Int.mul_comm p d, Int.mul_assoc 2 d p, Int.mul_assoc 2 p p]
  omega

end Readers
