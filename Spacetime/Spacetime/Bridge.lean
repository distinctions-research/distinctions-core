module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

/- Feed the first premise from Registration.dimension_three.
   No claim that this file derives sensitivity or the lower bound. -/
open Module
namespace ContactDimension
variable {V M : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]
 [Module.Finite ℝ M]

theorem sandwich (mem : finrank ℝ M = 3) (lower : 3 ≤ finrank ℝ V)
    (response : V →ₗ[ℝ] M)
    (sensitive : ∀ v, v ≠ 0 → response v ≠ 0) :
    finrank ℝ V = 3 := by
  have inj : Function.Injective response := by
    intro x y h
    by_contra n
    apply sensitive (x-y) (sub_ne_zero.mpr n)
    rw [map_sub, h, sub_self]
  exact le_antisymm (mem ▸ LinearMap.finrank_le_finrank_of_injective inj) lower

omit [Module.Finite ℝ M] in
/-- A sign reversal of the entire response would have to reverse a nonzero
    bracket. Conjugation preserves the bracket. -/
theorem noMirror (cross : M →ₗ[ℝ] M →ₗ[ℝ] M)
    (response : V →ₗ[ℝ] M) (onto : Function.Surjective response)
    (U : M →ₗ[ℝ] M) (preserve : ∀ x y, U (cross x y) = cross (U x) (U y))
    (x y : M) (nonzero : cross x y ≠ 0) :
    ¬ (∀ v, U (response v) = response (-v)) := by
  intro mirror
  have flip (t : M) : U t = -t := by
    obtain ⟨v, rfl⟩ := onto t
    rw [mirror, map_neg]
  have h := preserve x y
  rw [flip, flip, flip, map_neg, map_neg, LinearMap.neg_apply, neg_neg] at h
  have hz : (2 : ℝ) • cross x y = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp h
  apply nonzero
  have hz' := congrArg (fun u : M => (2:ℝ)⁻¹ • u) hz
  simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)] using hz'

theorem seriesIdentity (a b x y : ℝ) :
    (a+b)*(a*(x-y)^2+b*y^2) =
    a*b*x^2 + ((a+b)*y-a*x)^2 := by ring

theorem excessSwap (s u v : ℝ) (hs : s^2 = 1) :
    (s*v)^2 + (s*u)^2 = u^2 + v^2 := by
  rw [mul_pow,mul_pow,hs]; ring

theorem relaxationCubic (a h z g l : ℝ) :
    (z+g)*(z^2+l*h)+l*(a-h)*z =
    z^3+g*z^2+l*a*z+g*h*l := by ring

end ContactDimension

namespace ContactDimension
/-- Assumes estimated edit support and the pure-sector dichotomy. -/
theorem switchCost {N b old new : ℕ} (empty : old = 0) (full : new = N)
    (support : new ≤ old + 60*b) : N ≤ 60*b := by omega

/-- The first mixed configuration at a one-third crossing. -/
theorem mixedStep {N b old new : ℕ}
    (before : 3*old < N) (after : N ≤ 3*new)
    (small : 180*b ≤ N) (support : new ≤ old + 60*b) :
    N ≤ 3*new ∧ 3*new ≤ 2*N := by omega

/-- Margins from the affine calculation, conditional on the input counts. -/
theorem neighborVote {n m : ℕ} (one : m ≤ n+1) (two : n ≤ m+1)
    (gap : n ≤ 8 ∨ 12 ≤ n) : (9 < m ↔ 9 < n) := by omega
end ContactDimension

#print axioms ContactDimension.sandwich
#print axioms ContactDimension.noMirror
#print axioms ContactDimension.seriesIdentity
#print axioms ContactDimension.excessSwap
#print axioms ContactDimension.relaxationCubic
#print axioms ContactDimension.switchCost
#print axioms ContactDimension.mixedStep
#print axioms ContactDimension.neighborVote
