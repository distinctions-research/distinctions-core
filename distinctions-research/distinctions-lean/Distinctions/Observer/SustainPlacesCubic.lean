module

public import Distinctions.Observer.SustainPlacesPair

@[expose] public section

/-!
# A polynomial test for support

A joint reader need only be challenged by (3x - x³)/2 on the normalized
projected sign. This test preserves the interval of valid expectations.
Its score inequality has the opposite sign to a squared error. Equality
therefore forces both local signs to act alike on the image.
-/

namespace Distinctions.Observer.Places

open Matrix

theorem bounded_challenge (x : ℝ) (h : |x| ≤ 1) : |(3*x - x^3)/2| ≤ 1 := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (x+1)) (show 0 ≤ 2-x by linarith)]
  · nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by linarith)]

namespace Weight
variable {ι A : Type*} [Fintype ι] [Ring A] [StarRing A] (t : Weight A)

theorem times_nat (X Y : Blocks ι A) (k : ℕ) :
    t.pair X (k • Y) = (k : ℝ) * t.pair X Y := by
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    rw [succ_nsmul, t.plus_right, ih, Nat.cast_succ, add_mul, one_mul]

theorem move_left (G X Y : Blocks ι A) :
    t.pair (G * X) Y = t.pair X (Gᴴ * Y) := by
  rw [pair, conjTranspose_mul, mul_assoc]
  rfl

variable (cyclic : ∀ a b, t.read (a*b) = t.read (b*a))

include cyclic in
theorem block_cycle (X Y : Blocks ι A) :
    t.read (X * Y).trace = t.read (Y * X).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => cyclic _ _

include cyclic in
theorem move_right (G X Y : Blocks ι A) :
    t.pair (G * X) Y = t.pair G (Y * Xᴴ) := by
  rw [pair, conjTranspose_mul, mul_assoc, t.block_cycle cyclic Xᴴ, mul_assoc]
  rfl

variable [DecidableEq ι]

/-- The left and right signs have squared scale k. The identity with X³
holds for an orthogonal projection onto an algebra containing X when
both signs project to X. The last inequality compares the joint cubic
challenge with the score obtained from the projected sign. -/
def Test (k : ℕ) (D X : Blocks ι A) : Prop :=
  Xᴴ = X ∧
  t.pair X ((3*k) • X - X * X * X) ≤ ((2*k : ℕ) : ℝ) * t.pair X X ∧
  ∃ G H : Blocks ι A, G - H = D + D ∧ Gᴴ * G = k • (1 : Blocks ι A) ∧
    Hᴴ * H = k • (1 : Blocks ι A) ∧
    t.pair G (X * X * X) = t.pair X (X * X * X) ∧
    t.pair H (X * X * X) = t.pair X (X * X * X)

include cyclic in
theorem exact_action {k : ℕ} {G X : Blocks ι A} (adj : Xᴴ = X)
    (sharp : Gᴴ * G = k • (1 : Blocks ι A))
    (third : t.pair G (X * X * X) = t.pair X (X * X * X))
    (test : t.pair X ((3*k) • X - X * X * X) ≤ ((2*k : ℕ) : ℝ) * t.pair X X) :
    G * X = X * X := by
  have norm : t.pair (G*X) (G*X) = (k : ℝ) * t.pair X X := by
    rw [t.move_left, ← mul_assoc, sharp, smul_mul_assoc, one_mul, t.times_nat]
  have cross : t.pair (G*X) (X*X) = t.pair X (X*X*X) := by
    rw [t.move_right cyclic, adj, third]
  have fourth : t.pair (X*X) (X*X) = t.pair X (X*X*X) := by
    rw [t.move_right cyclic, adj]
  rw [t.minus_right, t.times_nat, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_ofNat] at test
  apply sub_eq_zero.mp
  apply t.square_zero
  rw [t.minus_left, t.minus_right, t.minus_right, t.symm (X*X) (G*X), norm, cross, fourth]
  linarith

include cyclic in
theorem difference_kills {k : ℕ} {D X : Blocks ι A} (test : t.Test k D X) : D * X = 0 := by
  obtain ⟨adj,score,G,H,eq,gs,hs,gt,ht⟩ := test
  have g := t.exact_action cyclic adj gs gt score
  have h := t.exact_action cyclic adj hs ht score
  have twice : D * X + D * X = 0 := by
    rw [← add_mul, ← eq, sub_mul, g, h, sub_self]
  have low : t.pair (D * X) (D * X + D * X) = 0 := by rw [twice]; simp [pair]
  rw [t.plus_right] at low
  exact t.square_zero (by linarith)

include cyclic in
/-- Six tests suffice for a triple of axes. Scaling is one on individual
axes and two on unnormalized sums of two distinct axes. -/
theorem tested_support {M : ι → Blocks ι A}
    (single : ∀ a, t.Test 1 (bridge a) (M a))
    (sums : ∀ a b, a ≠ b → t.Test 2 (bridge a + bridge b) (M a + M b)) :
    Supported M where
  adjoint a := (single a).1
  axis a := t.difference_kills cyclic (single a)
  combined a b := by
    by_cases e : a = b
    · subst b
      simp only [add_mul, mul_add, t.difference_kills cyclic (single a), add_zero]
    · exact t.difference_kills cyclic (sums a b e)

end Weight
end Distinctions.Observer.Places
