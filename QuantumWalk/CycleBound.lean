module

public import Projection
public import Indicator
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Concentration against the class of long cycles

The full-cycle indicator on a nonempty alphabet is a signed sum of at
most 2^(|A|-1) subgroup characters. Apply the regular representation
estimate separately to each, then use the finite Cauchy–Schwarz inequality.
-/

namespace ShuffleWalk

open Finset
open scoped Classical

variable {I K : Type*} [Fintype K]

private theorem sum_energy_bound (s : Finset I) (v : I → K → ℂ)
    (h : ∀ i ∈ s, ∑ k, ‖v i k‖ ^ 2 ≤ (1 : ℝ)) :
    ∑ k, ‖∑ i ∈ s, v i k‖ ^ 2 ≤ (s.card : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ k, (s.card : ℝ) * ∑ i ∈ s, ‖v i k‖ ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun i => v i k)) 2)
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖v i k‖)
    _ = (s.card : ℝ) * ∑ i ∈ s, ∑ k, ‖v i k‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (s.card : ℝ) * ∑ _i ∈ s, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by simp [sq]

variable {G A : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]

/-- A bound on the full-cycle sums over any disjoint translates of the
embedded permutation group. All input data are finite, and the choice
of the point marking the cycle is arbitrary. -/
theorem cycle_projection_bound_sharp (ψ : G → ℂ)
    (ortho : ∀ a b : G, ∑ g : G, ψ (a * g) * star (ψ (b * g)) =
      if a = b then (1 : ℂ) else 0)
    (embed : Equiv.Perm A →* G) (reps : K → G)
    (hinj : Function.Injective (fun p : Equiv.Perm A × K => embed p.1 * reps p.2))
    (a : A) :
    ∑ k, ‖∑ p : Equiv.Perm A, (if ∀ b, p.SameCycle a b then
      ψ (embed p * reps k) else 0)‖ ^ 2 ≤ (4 : ℝ) ^ (Fintype.card A - 1) := by
  let s := (univ.erase a).powerset
  let v : Finset A → K → ℂ := fun B k => (-1 : ℂ)^B.card *
    ∑ p : stab B, stabSign B p * ψ (embed p.val * reps k)
  have eq (k : K) : (∑ p : Equiv.Perm A, (if ∀ b, p.SameCycle a b then
      ψ (embed p * reps k) else 0)) = ∑ B ∈ s, v B k := by
    rw [cycle_indicator_sum a (fun p => ψ (embed p * reps k))]
    have sets : s = univ.filter (fun B : Finset A => a ∉ B) := by
      ext B
      simp [s, Finset.subset_erase]
    rw [sets, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hB : a ∈ B <;> simp [v, hB]
  simp_rw [eq]
  have card : (s.card : ℝ)^2 = (4 : ℝ)^(Fintype.card A - 1) := by
    simp only [s, Finset.card_powerset, Finset.card_erase_of_mem (mem_univ a),
      Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [← card]
  apply sum_energy_bound
  intro B _
  have injB : Function.Injective (fun x : stab B × K =>
      (embed.comp (stab B).subtype) x.1 * reps x.2) := by
    rintro ⟨p, k⟩ ⟨q, l⟩ h
    have eq' : (p.val, k) = (q.val, l) := hinj (a₁ := (p.val, k)) (a₂ := (q.val, l)) h
    exact Prod.ext (Subtype.ext (Prod.mk.inj eq').1) (Prod.mk.inj eq').2
  have hp := projection_bound ψ ortho (embed.comp (stab B).subtype) reps injB
    (stabSign B) (norm_stabSign B)
  simpa [v, norm_mul, norm_pow] using hp

/-- A version with the simpler power 4^|A|. -/
theorem cycle_projection_bound (ψ : G → ℂ)
    (ortho : ∀ a b : G, ∑ g : G, ψ (a * g) * star (ψ (b * g)) =
      if a = b then (1 : ℂ) else 0)
    (embed : Equiv.Perm A →* G) (reps : K → G)
    (hinj : Function.Injective (fun p : Equiv.Perm A × K => embed p.1 * reps p.2))
    (a : A) :
    ∑ k, ‖∑ p : Equiv.Perm A, (if ∀ b, p.SameCycle a b then
      ψ (embed p * reps k) else 0)‖ ^ 2 ≤ (4 : ℝ) ^ (Fintype.card A) :=
  le_trans (cycle_projection_bound_sharp ψ ortho embed reps hinj a)
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1))

end ShuffleWalk
