module

public import Packets
public import CycleBound
public import Tail

@[expose] public section

/-!
# From a conjugacy-invariant unitary to a bound on long cycles

For a fixed support and fixed permutation of its complement, all full
cycles on the support have the same amplitude. The squared norm of their
sum is therefore their total probability times their number. Applying the
character projection bound and summing over possible supports proves the
tail estimate without enumerating irreducible representations.
-/

open Equiv Equiv.Perm Finset
open scoped Nat
noncomputable section
namespace ShuffleWalk

private theorem constant_norm_sq {I : Type*} (s : Finset I) (v : I → ℂ)
    (he : ∀ i ∈ s, ∀ j ∈ s, v i = v j) :
    ‖∑ i ∈ s, v i‖ ^ 2 = (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  have hv := Finset.sum_eq_card_nsmul (s := s) (f := v) (b := v a)
    (fun i hi => he i hi a ha)
  have hw := Finset.sum_eq_card_nsmul (s := s) (f := fun i => ‖v i‖ ^ 2) (b := ‖v a‖ ^ 2)
    (fun i hi => congrArg (fun z : ℂ => ‖z‖ ^ 2) (he i hi a ha))
  rw [hv, hw, nsmul_eq_mul, nsmul_eq_mul, norm_mul, Complex.norm_natCast, mul_pow,
    sq (s.card : ℝ), mul_assoc]

private theorem weighted_cover {I X : Type*} [DecidableEq X]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (s : Finset X) (idx : Finset I) (sets : I → Finset X)
    (cover : ∀ x ∈ s, ∃ i ∈ idx, x ∈ sets i) :
    ∑ x ∈ s, f x ≤ ∑ i ∈ idx, ∑ x ∈ sets i, f x := by
  calc
    _ ≤ ∑ x ∈ s, ∑ i ∈ idx, if x ∈ sets i then f x else 0 := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨i, hi, hxi⟩ := cover x hx
      have pos (j : I) (_ : j ∈ idx) : 0 ≤ if x ∈ sets j then f x else 0 :=
        by split <;> simp [hf]
      simpa only [ite_eq_left hxi] using Finset.single_le_sum pos hi
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
        (fun _ _ _ => hf _)

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- All permutations containing a single cycle whose support is exactly S. -/
private def onSupport (S : Finset A) : Finset (Perm A) :=
  ((cycles S) ×ˢ (univ : Finset (Perm (Outside S)))).image (block S)

/-- Each possible k-element support costs at most 4^(k−1)/(k−1)!. -/
private theorem support_bound (ψ : Perm A → ℂ)
    (hc : ∀ x y, ψ (x * y * x⁻¹) = ψ y)
    (ho : ∀ a b : Perm A, ∑ g : Perm A, ψ (a * g) * star (ψ (b * g)) =
      if a = b then (1 : ℂ) else 0)
    (S : Finset A) (hne : S.Nonempty) :
    ∑ g ∈ onSupport S, ‖ψ g‖ ^ 2 ≤ (4 : ℝ)^(S.card - 1) / ((S.card - 1)! : ℝ) := by
  obtain ⟨x, hx⟩ := hne
  let a : S := ⟨x, hx⟩
  have e (q : Perm (Outside S)) (p : Perm S) (hp : p ∈ cycles S)
      (p' : Perm S) (hp' : p' ∈ cycles S) :
      ψ (block S (p, q)) = ψ (block S (p', q)) := by
    obtain ⟨r, rfl⟩ := isConj_iff.mp (cycles_conj hp hp')
    rw [← block_conjugate, hc]
  have proj := cycle_projection_bound_sharp ψ ho (ofSubtype : Perm S →* Perm A)
    (ofSubtype : Perm (Outside S) →* Perm A) (block_injective S) a
  rw [onSupport, Finset.sum_image (block_injective S).injOn, Finset.sum_product_right,
    le_div_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos _)), Finset.mul_sum]
  rw [Fintype.card_coe] at proj
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) proj
  intro q _
  have hs : univ.filter (fun p : Perm S => ∀ b, p.SameCycle a b) = cycles S := by
    ext p
    simp only [mem_filter, mem_univ, true_and, cycles_iff p a]
  rw [← Finset.sum_filter, hs]
  have hcst := constant_norm_sq (cycles S) (fun p => ψ (block S (p,q))) (e q)
  rw [cycles_count, Fintype.card_coe] at hcst
  exact hcst.symm

private theorem support_covered (g : Perm A) (K : ℕ) (hg : g ∈ (short K A)ᶜ) :
    ∃ k ∈ Icc (K+1) (Fintype.card A),
      g ∈ (powersetCard k (univ : Finset A)).biUnion onSupport := by
  obtain ⟨a, ha⟩ := not_forall.mp (mt mem_short.mpr (mem_compl.mp hg))
  let S := orbitAt g a
  refine ⟨S.card, mem_Icc.mpr ⟨Nat.lt_of_not_ge ha, card_le_univ _⟩,
    mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, ?_⟩⟩
  exact mem_image.mpr ⟨_, mem_product.mpr ⟨orbit_cycle g a, mem_univ _⟩,
    block_restrict g S (orbit_invariant g a)⟩

/-- Probability of seeing any cycle longer than K. The same bound holds
for every central amplitude whose translates are orthonormal. -/
theorem long_bound (ψ : Perm A → ℂ)
    (hc : ∀ x y, ψ (x * y * x⁻¹) = ψ y)
    (ho : ∀ a b : Perm A, ∑ g : Perm A, ψ (a * g) * star (ψ (b * g)) =
      if a = b then (1 : ℂ) else 0)
    (K : ℕ) :
    ∑ g ∈ (short K A)ᶜ, ‖ψ g‖ ^ 2 ≤ tail (Fintype.card A) (K+1) := by
  let supports (k : ℕ) := powersetCard k (univ : Finset A)
  let packet (k : ℕ) := (supports k).biUnion onSupport
  apply (weighted_cover (fun g => ‖ψ g‖ ^ 2) (fun _ => sq_nonneg _) _
    (Icc (K+1) (Fintype.card A)) packet (fun g => support_covered g K)).trans
  unfold tail
  refine Finset.sum_le_sum fun k hk => ?_
  apply (weighted_cover (fun g => ‖ψ g‖ ^ 2) (fun _ => sq_nonneg _) _
    (supports k) onSupport (fun _ hg => mem_biUnion.mp hg)).trans
  have count : (supports k).card = (Fintype.card A).choose k := by
    simp only [supports, card_powersetCard, card_univ]
  rw [← count, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun S hS => ?_
  have size := (mem_powersetCard.mp hS).2
  have pos : 0 < S.card := by rw [size]; exact lt_of_lt_of_le (Nat.zero_lt_succ K) (mem_Icc.mp hk).1
  simpa only [size] using support_bound ψ hc ho S (Finset.card_pos.mp pos)

end ShuffleWalk
