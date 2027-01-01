module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Recovering both interchanges from a single crossing

The two spectral lists are {1, xy} and {x, y}. Their sums differ by
(1 - x)(1 - y). The crossing plus a multiple of its inverse is constant
on each list. This works even when either list has a repeated value.

Each pair factor below is twice the normalized gate. The whole crossing
is therefore four times the physical operator after its global phase
has been removed. Nonzero scalar factors preserve the commutant.
-/

namespace Distinctions.Observer.SustainSlot

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A pair with interchange F and relative phase x. -/
def factor (x : K) (F : A) : A := (1 + x) • (1 : A) + (1 - x) • F

def crossing (x y : K) (F G : A) : A := factor x F * factor y G

theorem cancel_scalar {a : K} (ha : a ≠ 0) {U V : A} (h : a • U = a • V) : U = V := by
  have e := congrArg (fun b : A => a⁻¹ • b) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using e

theorem scalar_commutes {a : K} (ha : a ≠ 0) (H U : A) :
    Commute H (a • U) ↔ Commute H U := by
  change H * (a • U) = (a • U) * H ↔ H * U = U * H
  rw [mul_smul_comm, smul_mul_assoc]
  exact ⟨cancel_scalar ha, fun h => congrArg (a • ·) h⟩

theorem preserves_factor {H F : A} (h : Commute H F) (x : K) :
    Commute H (factor x F) := by
  change H * _ = _ * H
  rw [factor, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, mul_one, one_mul, h.eq]

theorem factors_commute {F G : A} (h : Commute F G) (x y : K) :
    Commute (factor x F) (factor y G) :=
  preserves_factor (preserves_factor h.symm x).symm y

theorem reverse_factor {F : A} (f : F * F = 1) (x : K) :
    factor x F * factor x (-F) = (4 * x) • (1 : A) := by
  rw [factor, factor, smul_neg]
  rw [add_mul, mul_add ((1+x) • (1 : A)), mul_add ((1-x) • F)]
  simp only [mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, f, smul_smul]
  rw [mul_comm (1 + x) (1 - x)]
  have e : 4 * x = (1 + x) * (1 + x) - (1 - x) * (1 - x) := by ring
  rw [e, sub_smul]
  abel

/-- The companion with both interchange signs reversed is a scaled inverse. -/
theorem reverse_crossing {F G : A} (f : F * F = 1) (g : G * G = 1)
    (fg : Commute F G) (x y : K) :
    crossing x y F G * crossing x y (-F) (-G) = ((4*x)*(4*y)) • (1 : A) := by
  have h : Commute G (-F) := by
    change G * -F = -F * G
    rw [mul_neg, neg_mul, fg.eq]
  rw [crossing, crossing, mul_assoc, ← mul_assoc (factor y G), (factors_commute h y x).eq,
    mul_assoc (factor x (-F)), ← mul_assoc, reverse_factor f, reverse_factor g,
    smul_mul_assoc, one_mul, smul_smul]

theorem crossing_terms (x y : K) (F G : A) :
    crossing x y F G =
      ((1+x)*(1+y)) • (1 : A) + ((1+x)*(1-y)) • G +
      (((1-x)*(1+y)) • F + ((1-x)*(1-y)) • (F*G)) := by
  rw [crossing, factor, factor, add_mul, mul_add ((1+x) • (1 : A)), mul_add ((1-x) • F)]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  rw [mul_comm (1+y) (1+x), mul_comm (1-y) (1+x), mul_comm (1+y) (1-x), mul_comm (1-y) (1-x)]

/-- Adding the companion erases precisely the single-interchange terms. -/
theorem crossing_sum (x y : K) (F G : A) :
    crossing x y F G + crossing x y (-F) (-G) =
      (2 * ((1+x)*(1+y))) • (1 : A) + (2 * ((1-x)*(1-y))) • (F*G) := by
  rw [crossing_terms, crossing_terms, neg_mul_neg, smul_neg, smul_neg, two_mul, two_mul,
    add_smul (_ * _) (_ * _), add_smul (_ * _) (_ * _)]
  abel

theorem companion_commutes {H U V : A} {a : K} (ha : a ≠ 0)
    (uv : U * V = a • (1 : A)) (vu : V * U = a • (1 : A)) (h : Commute H U) :
    Commute H V := by
  apply cancel_scalar ha
  calc
    a • (H * V) = (V * U) * H * V := by rw [vu, smul_mul_assoc, one_mul, smul_mul_assoc]
    _ = V * H * (U * V) := by rw [mul_assoc V U H, ← h.eq, mul_assoc, mul_assoc, mul_assoc]
    _ = a • (V * H) := by rw [uv, mul_smul_comm, mul_one]

variable [CharZero K]

/-- Every observable fixed by the crossing respects simultaneous interchange.
No inequality between x and y or between xy and one is required. -/
theorem interchange {x y : K} {F G H : A}
    (f : F * F = 1) (g : G * G = 1) (fg : Commute F G)
    (x0 : x ≠ 0) (y0 : y ≠ 0) (x1 : x ≠ 1) (y1 : y ≠ 1)
    (fixed : Commute H (crossing x y F G)) : Commute H (F * G) := by
  have ng : Commute (-F) (-G) := by
    change -F * -G = -G * -F
    rw [neg_mul_neg, neg_mul_neg, fg.eq]
  have r := reverse_crossing (F := -F) (G := -G) (by rw [neg_mul_neg, f])
    (by rw [neg_mul_neg, g]) ng x y
  rw [neg_neg, neg_neg] at r
  have nz : (4*x)*(4*y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) x0) (mul_ne_zero (by norm_num) y0)
  have both := fixed.add_right (companion_commutes nz (reverse_crossing f g fg x y) r fixed)
  rw [crossing_sum] at both
  have gap : 2 * ((1-x)*(1-y)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (sub_ne_zero.mpr x1.symm) (sub_ne_zero.mpr y1.symm))
  apply (scalar_commutes gap _ _).mp
  have off := both.eq
  rw [mul_add H, add_mul _ _ H, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at off
  exact add_left_cancel off

end Distinctions.Observer.SustainSlot
