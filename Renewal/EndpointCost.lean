module

public import RenewalLaw

@[expose] public section

/-!
# The cost of handing on a binary answer

For two equally likely entrance signs, write X and Y for the two
conditional resident laws. At each site the least squared prediction
loss is XY/(X+Y). This is at least min(X,Y)/2, the contribution to
the best classification error. The sum gives the failure probability
of a reflected endpoint coupling when reversal exchanges X and Y.

The numerical results concern opposite geometric laws on a ladder.
Eight sites give 2862229689/10308854815250. Nine sites give
183995436621360983121/1817459705555261825390242. These are bounds
for the specified endpoint model. The calculation does not provide
a physical process that generates its entrance or exit rates.
-/

namespace EndpointCost
open Collision

/-- Use a/b as a prediction. Multiplication by b²(X+Y) clears
both denominators. Equality holds at a/b = Y/(X+Y). -/
theorem square_loss (x y a b : Int) :
    (x+y)*(x*a*a + y*(b-a)*(b-a)) =
      x*y*b*b + (x*a-y*(b-a))*(x*a-y*(b-a)) := by
  renewal_poly

theorem square_floor (x y a b : Int) :
    x*y*b*b ≤ (x+y)*(x*a*a + y*(b-a)*(b-a)) := by
  rw [square_loss]
  have h : 0 ≤ (x*a-y*(b-a))*(x*a-y*(b-a)) := by
    by_cases p : 0 ≤ x*a-y*(b-a)
    · exact Int.mul_nonneg p p
    · have v : 0 ≤ -(x*a-y*(b-a)) := by omega
      have t := Int.mul_nonneg v v
      rwa [Int.neg_mul_neg] at t
  omega

theorem posterior_exact (x y : Int) :
    (x+y)*(x*y*y + y*((x+y)-y)*((x+y)-y)) = x*y*(x+y)*(x+y) := by
  rw [square_loss, Int.add_sub_cancel, Int.mul_comm y x, Int.sub_self,
    Int.zero_mul, Int.add_zero]

/-- The endpoint failure dominates the equal-prior error, site by site. -/
theorem classification_floor (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y * (x+y) ≤ 2*x*y := by
  by_cases h : x ≤ y
  · rw [Int.min_eq_left h, Int.mul_add, Int.mul_assoc 2]
    have := Int.mul_le_mul_of_nonneg_left h hx
    omega
  · rw [Int.min_eq_right (by omega), Int.mul_add, Int.mul_comm y x, Int.mul_assoc 2]
    have := Int.mul_le_mul_of_nonneg_right (show y ≤ x by omega) hy
    omega

/-- Exact rational addition without any division or rounding. -/
def add (u v : Nat × Nat) : Nat × Nat :=
  (u.1*v.2 + v.1*u.2, u.2*v.2)

def site (x y : Nat) : Nat × Nat := (x*y, x+y)

/-- First k sites of the length n ladder, with unnormalized weights. -/
def partialCost (n : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | k+1 => add (partialCost n k) (site (9^k) (9^(n-1-k)))

def mass : Nat → Nat
  | 0 => 0
  | k+1 => mass k + 9^k

def loss (n : Nat) : Nat × Nat :=
  let z := partialCost n n
  (z.1, z.2 * mass n)

theorem den_pos (n k : Nat) : 0 < (partialCost n k).2 := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    exact Nat.mul_pos ih (Nat.add_pos_left (Nat.pow_pos (by decide : 0 < 9)) _)

theorem loss_pos (n : Nat) : 0 < (loss (n+1)).2 := by
  exact Nat.mul_pos (den_pos _ _) (Nat.add_pos_right _ (Nat.pow_pos (by decide : 0 < 9)))

theorem eight_exact :
    (loss 8).1 * 10308854815250 = (loss 8).2 * 2862229689 := by
  decide +kernel

theorem nine_exact :
    (loss 9).1 * 1817459705555261825390242 =
      (loss 9).2 * 183995436621360983121 := by
  decide +kernel

theorem eight_fails : 154472 * (loss 8).2 < 10^9 * (loss 8).1 := by
  decide +kernel

theorem nine_passes : 10^9 * (loss 9).1 < 154472 * (loss 9).2 := by
  decide +kernel

end EndpointCost
