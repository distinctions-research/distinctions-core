module

public import Packets
public import UniformTable

@[expose] public section

/-!
# Counting permutations with only short cycles

Mark an arbitrary letter and split off its entire orbit. For each size k
there are (n choose k) choices of the orbit, (k-1)! cyclic orders and k
choices for the mark. Only short cycles may appear on the complement.
The resulting upper recurrence suffices for the two uniform estimates.
-/

open Equiv Equiv.Perm Finset
open scoped Nat
noncomputable section
namespace ShuffleWalk

variable {A : Type*} [Fintype A] [DecidableEq A]

def marked (K : ℕ) (S : Finset A) : Finset (Perm A × A) :=
  (((cycles S) ×ˢ (short K (Outside S))).image (block S)) ×ˢ S

theorem marked_card (K : ℕ) (S : Finset A) (h : 0 < S.card) :
    (marked K S).card = (S.card)! * (short K (Outside S)).card := by
  rw [marked, card_product, card_image_of_injective _ (block_injective S), card_product,
    cycles_count, Fintype.card_coe, mul_comm, ← mul_assoc, Nat.mul_factorial_pred h.ne']

theorem mark_cover (K : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (short K A) ×ˢ (univ : Finset A) ⊆
      (Icc 1 (min K (Fintype.card A))).biUnion (fun k =>
        (powersetCard k univ).biUnion (fun S : Finset A => marked K S)) := by
  rintro ⟨g,a⟩ h
  have hg := (mem_product.mp h).1
  have ha : a ∈ orbitAt g a := mem_orbitAt.mpr .rfl
  have hi := orbit_invariant g a
  refine mem_biUnion.mpr ⟨(orbitAt g a).card, mem_Icc.mpr
    ⟨card_pos.mpr ⟨a,ha⟩, le_min (mem_short.mp hg a) (card_le_univ _)⟩, ?_⟩
  refine mem_biUnion.mpr ⟨orbitAt g a, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩, ?_⟩
  exact mem_product.mpr ⟨mem_image.mpr ⟨_,mem_product.mpr
    ⟨orbit_cycle g a, short_restrict hg (fun x => not_congr (hi x))⟩,
    block_restrict g _ hi⟩, ha⟩

theorem mark_count (K : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (short K A).card * Fintype.card A ≤
      ∑ k ∈ Icc 1 (min K (Fintype.card A)), ∑ S ∈ powersetCard k (univ : Finset A),
        (marked K S).card := by
  have h := card_le_card (mark_cover K A)
  rw [card_product,card_univ] at h
  exact h.trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))

theorem outside_card (S : Finset A) :
    Fintype.card (Outside S) = Fintype.card A - S.card := by
  simpa only [Fintype.card_coe] using Fintype.card_subtype_compl (fun x => x ∈ S)

/-- One recurrence step with an arbitrary common denominator c. Each
smaller deck may have a different type of labels. -/
theorem short_step (K c : ℕ) (b : ℕ → ℕ) (A : Type*) [Fintype A] [DecidableEq A]
    (ih : ∀ S : Finset A, 0 < S.card →
      c * (short K (Outside S)).card ≤ b (Fintype.card A - S.card) * (Fintype.card A - S.card)!) :
    c * (short K A).card * Fintype.card A ≤
      (∑ k ∈ Icc 1 (min K (Fintype.card A)), b (Fintype.card A - k)) * (Fintype.card A)! := by
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left c (mark_count K A)).trans ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
  have hk' := hk2.trans (min_le_right _ _)
  rw [mul_sum]
  calc
    _ ≤ ∑ _S ∈ powersetCard k (univ : Finset A),
        k ! * (b (Fintype.card A-k) * (Fintype.card A-k)!) := by
      refine sum_le_sum fun S hs => ?_
      have he := (mem_powersetCard.mp hs).2
      have hp : 0 < S.card := he.symm ▸ hk1
      rw [marked_card K S hp, mul_left_comm, ← he]
      exact Nat.mul_le_mul_left _ (ih S hp)
    _ = _ := by
      rw [sum_const, card_powersetCard, card_univ, smul_eq_mul,
        ← Nat.choose_mul_factorial_mul_factorial hk']
      ring

theorem short_bound (K : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (short K A).card * Fintype.card A ≤ K * (Fintype.card A)! := by
  have h := short_step K 1 (fun _ => 1) A (fun S _ => by
    simpa only [one_mul, Fintype.card_perm, outside_card] using card_le_univ (short K (Outside S)))
  simp only [one_mul, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul,
    mul_one] at h
  exact h.trans (Nat.mul_le_mul_right _ (min_le_left _ _))

/-- Uniform count on each deck size by strong induction. The table is
an upper bound, so no exact recurrence or exact enumeration is assumed. -/
theorem short_count (n : ℕ) (hn : n ≤ 1000) (A : Type*) [Fintype A] [DecidableEq A]
    (hA : Fintype.card A = n) :
    10^9 * (short 190 A).card ≤ step n * n ! := by
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [step_zero]
      apply Nat.mul_le_mul_left
      simpa only [Fintype.card_perm, hA] using card_le_univ (short 190 A)
    have smaller : ∀ S : Finset A, 0 < S.card →
        10^9 * (short 190 (Outside S)).card ≤
          step (Fintype.card A - S.card) * (Fintype.card A - S.card)! := by
      intro S hs
      exact ih _ (by omega) (by omega) (Outside S) (outside_card S)
    have h := short_step 190 (10^9) step A smaller
    rw [hA] at h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    exact h.trans ((Nat.mul_le_mul_right _ (step_bound n hn)).trans_eq (by ring))

theorem short_thousand (A : Type*) [Fintype A] [DecidableEq A] (hA : Fintype.card A = 1000) :
    10^9 * (short 190 A).card ≤ 175095 * (Fintype.card A)! := by
  simpa only [hA, step_end] using short_count 1000 le_rfl A hA

end ShuffleWalk
