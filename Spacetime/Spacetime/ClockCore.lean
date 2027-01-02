module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The algebra of an exchange clock

The first part works in any associative algebra over a field of characteristic
zero. The two spectral inputs are commutation of H with D H D, and the square
of its odd part. Neither is inferred here from an exponential. The second part
constructs the change of coordinates explicitly on an arbitrary vector space.
-/

noncomputable section
namespace ClockCore

variable {𝕜 R : Type*} [Field 𝕜] [Ring R] [Algebra 𝕜 R]

/-- The terms that preserve and exchange the two signs of D. -/
def evenPart (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] (D H : R) : R :=
  (2 : 𝕜)⁻¹ • (H + D * H * D)

def oddPart (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] (D H : R) : R :=
  (2 : 𝕜)⁻¹ • (H - D * H * D)

/-- A clock of frequency g with a signed population D and a residual motion E. -/
structure Clock (D H E N : R) (g : 𝕜) : Prop where
  sign_sq : D * D = 1
  flip_sq : N * N = 1
  preserves : D * E = E * D
  reverses : D * N = -(N * D)
  independent : E * N = N * E
  split : H = E + g • N

section Algebra
variable [CharZero 𝕜] {g : 𝕜} {D H : R}

/-- Construct the normalized exchange directly from the odd part of H. -/
theorem clock_of_odd_square (hD : D * D = 1)
    (hcomm : H * (D * H * D) = (D * H * D) * H)
    (hg : g ≠ 0)
    (hsq : oddPart 𝕜 D H * oddPart 𝕜 D H = (g * g) • (1 : R)) :
    Clock D H (evenPart 𝕜 D H) (g⁻¹ • oddPart 𝕜 D H) g := by
  have hleft : D * (D * H * D) = H * D := by
    rw [← mul_assoc, ← mul_assoc, hD, one_mul]
  have hright : D * H * D * D = D * H := by
    rw [mul_assoc, hD, mul_one]
  refine ⟨hD, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, hsq, ← mul_smul, ← mul_smul,
        ← mul_inv, inv_mul_cancel₀ (mul_ne_zero hg hg), one_smul]
  · unfold evenPart
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hleft, hright, add_comm]
  · unfold oddPart
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hleft, hright,
      ← smul_neg, neg_sub]
  · rw [mul_smul_comm, smul_mul_assoc]
    unfold oddPart evenPart
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, sub_mul, mul_sub, hcomm, smul_add, smul_sub]
    abel
  · rw [smul_inv_smul₀ hg]
    unfold oddPart evenPart
    rw [← smul_add, show (H + D * H * D) + (H - D * H * D) = H + H by abel,
        ← two_smul 𝕜, inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]

end Algebra

section Consequences
variable {g : 𝕜} {D H E N : R}

/-- Every power of the residual generator is transported by the same involution. -/
theorem intertwine_pow (h : Clock D H E N g) (n : ℕ) :
    N * E ^ n * N = E ^ n := by
  have hpow : E ^ n * N = N * E ^ n := Commute.pow_left h.independent n
  rw [← hpow, mul_assoc, h.flip_sq, mul_one]

/-- The involution is conserved by the full generator. -/
theorem conserved (h : Clock D H E N g) : H * N = N * H := by
  rw [h.split, add_mul, mul_add, h.independent, smul_mul_assoc, mul_smul_comm]

end Consequences

section Coordinates
variable {M : Type*} [AddCommGroup M] [Module 𝕜 M]
variable {D H E N : Module.End 𝕜 M} {g : 𝕜}

/-- Coordinates in the positive sector. -/
def plus (D : Module.End 𝕜 M) : Submodule 𝕜 M where
  carrier := {x | D x = x}
  zero_mem' := map_zero D
  add_mem' := by
    intro x y hx hy
    exact (map_add D x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro a x hx
    exact (map_smul D a x).trans (congrArg (a • ·) hx)

theorem flip_pos (h : Clock D H E N g) {x : M} (hx : D x = x) :
    D (N x) = -N x := by
  rw [← mul_apply_eq_comp, h.reverses, LinearMap.neg_apply, mul_apply_eq_comp, hx]

theorem flip_neg (h : Clock D H E N g) {x : M} (hx : D x = -x) :
    D (N x) = N x := by
  rw [← mul_apply_eq_comp, h.reverses, LinearMap.neg_apply, mul_apply_eq_comp,
      hx, map_neg, neg_neg]

theorem flip_twice (h : Clock D H E N g) (x : M) : N (N x) = x := by
  rw [← mul_apply_eq_comp, h.flip_sq, one_apply_eq_self]

theorem sign_twice (h : Clock D H E N g) (x : M) : D (D x) = x := by
  rw [← mul_apply_eq_comp, h.sign_sq, one_apply_eq_self]

/-- Restrict the residual generator to the positive sector. -/
def commonMotion (h : Clock D H E N g) : Module.End 𝕜 (plus D) :=
  E.restrict (by
    intro x hx
    change D (E x) = E x
    rw [← mul_apply_eq_comp, h.preserves, mul_apply_eq_comp, show D x = x from hx])

variable [CharZero 𝕜]

/-- The forward map applies N to the second component. Its inverse uses
only N and the complementary sign projectors. -/
def align (h : Clock D H E N g) : (plus D × plus D) ≃ₗ[𝕜] M where
  toFun z := z.1.val + N z.2.val
  invFun x :=
    (⟨(2 : 𝕜)⁻¹ • (x + D x), by
        change D (_ • _) = _
        rw [map_smul, map_add, sign_twice h, add_comm]⟩,
     ⟨N ((2 : 𝕜)⁻¹ • (x - D x)), by
        apply flip_neg h
        rw [map_smul, map_sub, sign_twice h, ← smul_neg, neg_sub]⟩)
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    change D x = x at hx
    change D y = y at hy
    apply Prod.ext
    · apply Subtype.ext
      change (2 : 𝕜)⁻¹ • (x + N y + D (x + N y)) = x
      rw [map_add, hx, flip_pos h hy, show x + N y + (x + -N y) = x + x by abel,
          ← two_smul 𝕜, inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]
    · apply Subtype.ext
      change N ((2 : 𝕜)⁻¹ • (x + N y - D (x + N y))) = y
      rw [map_add, hx, flip_pos h hy, show x + N y - (x + -N y) = N y + N y by abel,
          ← two_smul 𝕜, inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0), flip_twice h]
  right_inv x := by
    change (2 : 𝕜)⁻¹ • (x + D x) + N (N ((2 : 𝕜)⁻¹ • (x - D x))) = x
    rw [flip_twice h, ← smul_add, show x + D x + (x - D x) = x + x by abel,
        ← two_smul 𝕜, inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0)]
  map_add' x y := by
    change (x.1.val + y.1.val) + N (x.2.val + y.2.val) = _
    rw [map_add, add_add_add_comm]
  map_smul' a x := by
    change a • x.1.val + N (a • x.2.val) = a • (x.1.val + N x.2.val)
    rw [map_smul, smul_add]

/-- In the aligned coordinates D reads out the sign. -/
theorem sign_form (h : Clock D H E N g) (x y : plus D) :
    D (align h (x,y)) = align h (x,-y) := by
  change D (x.val + N y.val) = x.val + N (-y.val)
  rw [map_add, show D x.val = x.val from x.property, flip_pos h y.property, map_neg]

/-- In the aligned coordinates N exchanges the two entries. -/
theorem exchange_form (h : Clock D H E N g) (x y : plus D) :
    N (align h (x,y)) = align h (y,x) := by
  change N (x.val + N y.val) = y.val + N x.val
  rw [map_add, flip_twice h, add_comm]

/-- The same operator acts independently on both entries. -/
theorem motion_form (h : Clock D H E N g) (x y : plus D) :
    E (align h (x,y)) = align h (commonMotion h x, commonMotion h y) := by
  change E (x.val + N y.val) = E x.val + N (E y.val)
  rw [map_add, ← mul_apply_eq_comp E N, h.independent, mul_apply_eq_comp]

/-- Full generator form, including the physical exchange strength. -/
theorem clock_factorization (h : Clock D H E N g) (x y : plus D) :
    H (align h (x,y)) =
      align h (commonMotion h x + g • y, commonMotion h y + g • x) := by
  calc
    _ = (E + g • N) (align h (x,y)) := by exact DFunLike.congr_fun h.split _
    _ = align h (commonMotion h x, commonMotion h y) + g • align h (y,x) := by
      rw [LinearMap.add_apply, LinearMap.smul_apply, motion_form h, exchange_form h]
    _ = _ := by rw [← map_smul, ← map_add]; rfl

/-- Assemble the full change of coordinates directly from the two spectral inputs. -/
theorem factor_from_spectral (hD : D * D = 1)
    (hcomm : H * (D * H * D) = (D * H * D) * H)
    (hg : g ≠ 0)
    (hsq : oddPart 𝕜 D H * oddPart 𝕜 D H = (g * g) • (1 : Module.End 𝕜 M)) :
    ∃ (F : (plus D × plus D) ≃ₗ[𝕜] M) (A : Module.End 𝕜 (plus D)),
      ∀ x y : plus D,
      D (F (x,y)) = F (x,-y) ∧
      (g⁻¹ • oddPart 𝕜 D H) (F (x,y)) = F (y,x) ∧
      H (F (x,y)) = F (A x + g • y, A y + g • x) := by
  have h := clock_of_odd_square hD hcomm hg hsq
  exact ⟨align h, commonMotion h, fun x y =>
    ⟨sign_form h x y, exchange_form h x y, clock_factorization h x y⟩⟩

end Coordinates

#print axioms clock_of_odd_square
#print axioms intertwine_pow
#print axioms conserved
#print axioms flip_pos
#print axioms flip_neg
#print axioms flip_twice
#print axioms sign_twice
#print axioms commonMotion
#print axioms align
#print axioms sign_form
#print axioms exchange_form
#print axioms motion_form
#print axioms clock_factorization
#print axioms factor_from_spectral

end ClockCore
