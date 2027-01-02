module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

namespace Honeycomb14

/-- Any three corners of the 2 by 2 choice table are enough, after renaming
the two alternatives separately at each end. -/
theorem threeCorners {R : Type*} [AddGroup R] {a b c d : R}
    (ac : a + c = 0) (ad : a + d = 0) (bc : b + c = 0) :
    a = b ∧ c = d ∧ b + d = 0 := by
  have ab : a = b := add_right_cancel (ac.trans bc.symm)
  have cd : c = d := add_left_cancel (ac.trans ad.symm)
  exact ⟨ab, cd, by rw [← ab, ad]⟩

/-- Equality of the two local ratios forces a self-adjoint factor
and a factorization of all three forward blocks. The other three blocks
are their adjoints. G can be a group of invertible matrices. -/
theorem triangle {G : Type*} [Group G] [StarMul G] (x y z : G)
    (h : x*(star z)⁻¹*(star y) = y*z⁻¹*(star x)) :
    ∃ S A B : G, star S = S ∧ x = S*star A ∧ y = S*star B ∧ z = A*S*star B := by
  let S := y*z⁻¹*star x
  have hs : star S = S := by
    unfold S
    rw [star_mul, star_mul, star_inv, star_star, ← mul_assoc]
    exact h
  refine ⟨S, (star x)*S⁻¹, (star y)*S⁻¹, hs, ?_, ?_, ?_⟩
  · rw [star_mul, star_inv, hs, star_star]
    group
  · rw [star_mul, star_inv, hs, star_star]
    group
  · rw [star_mul, star_inv, hs, star_star]
    unfold S
    group

/-- A shared service gauge normalizes every block at the same junction.
No unitary assumption on X, Y or the common frame F is needed. -/
theorem gauge {G : Type*} [Group G] [StarMul G] (X Y S U V F : G)
    (left : star X * U = F) (right : star Y * V = F) :
    star U * (X*S*star Y) * V = star F * S * F := by
  have e : star U * X = star F := by rw [← left, star_mul, star_star]
  rw [← mul_assoc, ← mul_assoc, e, mul_assoc _ (star Y) V, right]

/-- At a membership shared by two junctions, put the opposite sign
inside the second local factor T. The equal ratios and cancellation
of the original assignment identify the two gauge proposals and
their transformed junction factors. -/
theorem synchronize {G : Type*} [Group G] [StarMul G] (X Y S T F E : G)
    (ratio : X*S*star X = Y*T*star Y) (cancel : X*S*F = Y*T*E) :
    (star X)⁻¹ * F = (star Y)⁻¹ * E ∧ star F*S*F = star E*T*E := by
  let U := (star X)⁻¹ * F
  let V := (star Y)⁻¹ * E
  have left : star X * U = F := by unfold U; group
  have right : star Y * V = E := by unfold V; group
  have eq : U = V := by
    apply mul_left_cancel (a := X*S*star X)
    calc
      _ = X*S*F := by rw [mul_assoc _ (star X) U, left]
      _ = Y*T*E := cancel
      _ = _ := by rw [ratio, mul_assoc _ (star Y) V, right]
  refine ⟨eq, ?_⟩
  rw [← gauge X X S U U F left left, ← gauge Y Y T V V E right right, eq, ratio]

/-- Two signs of the second arrival coefficient suffice in any unital
algebra. No diagonalization or prior commutation is assumed. -/
theorem twoSigns {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]
    (A D : R) (c d : K) (u : IsUnit A)
    (plus : D*A + A*D + A*A = c • A)
    (minus : D*A + A*D - A*A = d • A) :
    A = ((c-d)/2) • (1:R) ∧ D = ((c+d)/4) • (1:R) := by
  have diff : A*A = ((c-d)/2) • A := by
    calc
      _ = (1/2:K) • ((D*A + A*D + A*A) - (D*A + A*D - A*A)) := by module
      _ = _ := by rw [plus, minus]; module
  have scalar : A = ((c-d)/2) • (1:R) := by
    apply u.mul_left_cancel
    rw [mul_smul_comm, mul_one]
    exact diff
  have comm : A*D = D*A := by
    rw [scalar, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have half : D*A = ((c+d)/4) • A := by
    calc
      _ = (1/4:K) • ((D*A + A*D + A*A) + (D*A + A*D - A*A)) := by
        rw [comm]
        module
      _ = _ := by rw [plus, minus]; module
  refine ⟨scalar, ?_⟩
  apply u.mul_right_cancel
  rw [smul_mul_assoc, one_mul]
  exact half

#print axioms threeCorners
#print axioms triangle
#print axioms gauge
#print axioms synchronize
#print axioms twoSigns

end Honeycomb14
