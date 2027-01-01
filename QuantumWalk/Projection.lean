module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# Character projections of a regular unitary

If all left translates of a vector are orthonormal, summing its translates
over an embedded finite group with a unitary one-dimensional character
produces a vector of squared norm equal to the group order. Its modulus
is constant on each orbit of left multiplication. Sampling one point from
each of any number of disjoint orbits therefore costs at most one in total
squared norm.
-/

namespace ShuffleWalk

open Finset

variable {G H K : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Group H] [Fintype H] [Fintype K]

private noncomputable def orbitSum (ψ : G → ℂ) (e : H →* G) (χ : H →* ℂ) (g : G) : ℂ :=
  ∑ h, χ h * ψ (e h * g)

omit [Fintype G] [DecidableEq G] in
private theorem orbitSum_norm (ψ : G → ℂ) (e : H →* G) (χ : H →* ℂ)
    (hχ : ∀ h, ‖χ h‖ = 1) (h : H) (g : G) :
    ‖orbitSum ψ e χ (e h * g)‖ = ‖orbitSum ψ e χ g‖ := by
  have eq : χ h * orbitSum ψ e χ (e h * g) = orbitSum ψ e χ g := by
    unfold orbitSum
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ ?_
    intro i
    change χ h * (χ i * ψ (e i * (e h * g))) = χ (i * h) * ψ (e (i * h) * g)
    rw [map_mul, map_mul, mul_assoc (e i), ← mul_assoc (χ h), mul_comm (χ h)]
  rw [← eq, norm_mul, hχ, one_mul]

private theorem orbitSum_energy (ψ : G → ℂ)
    (ortho : ∀ a b : G, ∑ g : G, ψ (a * g) * star (ψ (b * g)) =
      if a = b then (1 : ℂ) else 0)
    (e : H →* G) (he : Function.Injective e) (χ : H →* ℂ) (hχ : ∀ h, ‖χ h‖ = 1) :
    ∑ g : G, ‖orbitSum ψ e χ g‖ ^ 2 = (Fintype.card H : ℝ) := by
  classical
  have dot (h : H) :
      ∑ g, ψ (e h * g) * star (orbitSum ψ e χ g) = star (χ h) := by
    simp only [orbitSum, star_sum, star_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ortho, he.eq_iff]
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  calc
    _ = ∑ g, orbitSum ψ e χ g * star (orbitSum ψ e χ g) := by
      simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    _ = ∑ g, ∑ h, χ h * (ψ (e h * g) * star (orbitSum ψ e χ g)) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      change (∑ h, χ h * ψ (e h * g)) * _ = _
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    _ = ∑ h, χ h * star (χ h) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, dot]
    _ = _ := by simp [Complex.mul_conj', hχ]

/-- A signed sum over translates, evaluated at disjoint representatives.
No normality or commutativity of the embedded group is needed. -/
theorem projection_bound (ψ : G → ℂ)
    (ortho : ∀ a b : G, ∑ g : G, ψ (a * g) * star (ψ (b * g)) =
      if a = b then (1 : ℂ) else 0)
    (embed : H →* G) (reps : K → G)
    (hinj : Function.Injective (fun p : H × K => embed p.1 * reps p.2))
    (χ : H →* ℂ) (hχ : ∀ h, ‖χ h‖ = 1) :
    ∑ k, ‖∑ h, χ h * ψ (embed h * reps k)‖ ^ 2 ≤ (1 : ℝ) := by
  classical
  cases isEmpty_or_nonempty K with
  | inl hk => simp
  | inr hk =>
    obtain ⟨k₀⟩ := hk
    have he : Function.Injective embed := by
      intro h i eq
      exact congrArg Prod.fst (hinj (a₁ := (h, k₀)) (a₂ := (i, k₀)) (by simp [eq]))
    let E : G → ℝ := fun g => ‖orbitSum ψ embed χ g‖ ^ 2
    let ι : H × K → G := fun p => embed p.1 * reps p.2
    have hpos : 0 < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_one]
    calc
      _ = ∑ p : H × K, E (ι p) := by
        rw [Fintype.sum_prod_type]
        simp only [E, ι, orbitSum_norm ψ embed χ hχ]
        simp [orbitSum]
      _ = ∑ g ∈ univ.image ι, E g := (Finset.sum_image hinj.injOn).symm
      _ ≤ ∑ g : G, E g := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = _ := orbitSum_energy ψ ortho embed he χ hχ

end ShuffleWalk
