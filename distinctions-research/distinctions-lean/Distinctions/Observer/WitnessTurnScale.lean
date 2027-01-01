module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The binary four-corner identity

Doubling a span squares both sides. At an odd span the quotient of
1 + X^d by 1 + X takes value one at X = 1. Thus the left side has
exactly two factors of 1 + X and the right side has more if d > 1.
-/

namespace Distinctions.Observer.WitnessTurn

open Polynomial
noncomputable section

local instance : NoZeroDivisors (ZMod 2) := ⟨by decide⟩

abbrev Binary := Polynomial (ZMod 2)

/-- Identity on the scalar direction fixed by the exchange of the two bits. -/
def Closes (d : ℕ) : Prop :=
  (1 + X ^ (2 * d)) * (1 + X + X ^ 2 : Binary) ^ d =
    (1 + X ^ (3 * d)) * (1 + X : Binary) ^ d

theorem unit_scale : Closes 1 := by
  unfold Closes
  simp only [mul_one, pow_one]
  have cancel : (1 + X ^ 2 : Binary) * (1 + X + X ^ 2) =
      (1 + X ^ 3) * (1 + X) + (X ^ 2 + X ^ 2) := by ring
  rw [cancel, CharTwo.add_self_eq_zero, add_zero]

theorem doubled_scale (d : ℕ) : Closes (d * 2) ↔ Closes d := by
  unfold Closes
  rw [← mul_assoc 2 d 2, ← mul_assoc 3 d 2, pow_mul _ (2 * d) 2, pow_mul _ (3 * d) 2,
    pow_mul _ d 2, pow_mul _ d 2]
  have square (A : Binary) : 1 + A ^ 2 = (1 + A) ^ 2 := by
    rw [CharTwo.add_sq, one_pow]
  rw [square, square (X ^ (3 * d)), ← mul_pow, ← mul_pow,
    sq_eq_sq_iff_eq_or_eq_neg, CharTwo.neg_eq, or_self]

/-- A geometric sum, with the value of its removable quotient at one. -/
theorem scale_quotient (d : ℕ) :
    ∃ G : Binary, 1 + X ^ d = (1 + X) * G ∧ G.eval 1 = (d : ZMod 2) := by
  induction d with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [pow_zero, CharTwo.add_self_eq_zero, mul_zero]
    · rw [eval_zero, Nat.cast_zero]
  | succ d ih =>
    obtain ⟨G, h, e⟩ := ih
    refine ⟨G + X ^ d, ?_, ?_⟩
    · rw [mul_add, ← h, add_mul, one_mul, ← add_assoc, add_assoc 1, CharTwo.add_self_eq_zero,
        add_zero, pow_succ']
    · rw [eval_add, e, eval_pow, eval_X, one_pow, Nat.cast_succ]

/-- An odd positive span passes precisely at one. Dividing the purported
identity by the square of 1 + X leaves a unit on the left at X = 1. -/
theorem odd_scale {d : ℕ} (odd : Odd d) (h : Closes d) : d = 1 := by
  obtain ⟨k, hk⟩ := odd
  by_contra ne
  have more : 2 < d := by omega
  have nonzero : (1 + X : Binary) ≠ 0 := by
    rw [add_comm]
    simpa using X_add_C_ne_zero (1 : ZMod 2)
  obtain ⟨G, factor, at_one⟩ := scale_quotient d
  have one : G.eval 1 = 1 := by
    rw [at_one, hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      show (2 : ZMod 2) = 0 from CharTwo.two_eq_zero,
      zero_mul, zero_add, Nat.cast_one]
  have first : (1 + X ^ (2*d) : Binary) = (1 + X) ^ 2 * G ^ 2 := by
    rw [← mul_pow, ← factor, CharTwo.add_sq, one_pow, mul_comm 2 d, pow_mul]
  have split : (1 + X : Binary) ^ d = (1 + X) ^ 2 * (1 + X) ^ (d - 2) := by
    rw [← pow_add, Nat.add_sub_of_le more.le]
  unfold Closes at h
  rw [first, split, mul_assoc, mul_left_comm (1 + X ^ (3 * d))] at h
  have reduced := mul_left_cancel₀ (pow_ne_zero 2 nonzero) h
  have at_root := congrArg (Polynomial.eval (1 : ZMod 2)) reduced
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X, one, one_pow, CharTwo.add_self_eq_zero,
    zero_add, zero_mul, mul_one] at at_root
  exact one_ne_zero at_root

/-- Sharp criterion for the scalar identity. The scalar test includes one,
where the full two-bit operation still has to be checked separately. -/
theorem scalar_scale (d : ℕ) (hd : 0 < d) : Closes d ↔ ∃ k : ℕ, d = 2 ^ k := by
  constructor
  · induction d using Nat.strong_induction_on with
    | h d ih =>
      intro h
      rcases Nat.even_or_odd d with even | odd
      · obtain ⟨m, e⟩ := even
        have eq : d = m * 2 := by omega
        rw [eq, doubled_scale] at h
        obtain ⟨k, hk⟩ := ih m (by omega) (by omega) h
        exact ⟨k + 1, by rw [pow_succ, ← hk, eq]⟩
      · exact ⟨0, by rw [pow_zero]; exact odd_scale odd h⟩
  · rintro ⟨k, rfl⟩
    clear hd
    induction k with
    | zero => rw [pow_zero]; exact unit_scale
    | succ k ih => rwa [pow_succ, doubled_scale]

end
end Distinctions.Observer.WitnessTurn
