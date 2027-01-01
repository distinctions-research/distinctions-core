module

public import Basic

@[expose] public section

/-!
# Rounding and balancing the two sign groups

Assign zero to the nonnegative class. Rounding every entry to its class sign
moves its sum by at most the sum of its absolute deficits. On an odd set the
rounded sum has magnitude at least one. On an even set a bound strictly below
two forces equal class sizes.
-/

open Finset

namespace Distinctions

private theorem sign_card_bound {ι : Type*} (a : ι → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (s : Finset ι) :
    |2 * ((s.filter (fun j => 0 ≤ a j)).card : ℝ) - s.card| ≤
      |∑ j ∈ s, a j| + ∑ j ∈ s, (1 - |a j|) := by
  let r : ι → ℝ := fun j => 2 * (if 0 ≤ a j then 1 else 0) - 1
  have hd : ∀ j, |r j - a j| = 1 - |a j| := by
    intro j
    dsimp [r]
    rcases le_or_gt 0 (a j) with h | h
    · rw [ite_eq_left h, abs_of_nonneg h, abs_of_nonneg]
      · ring
      · linarith only [(abs_le.mp (ha j)).2]
    · rw [ite_eq_right (not_le.mpr h), abs_of_neg h, abs_of_nonpos]
      · ring
      · linarith only [(abs_le.mp (ha j)).1]
  have hs : ∑ j ∈ s, r j =
      2 * ((s.filter (fun j => 0 ≤ a j)).card : ℝ) - s.card := by
    dsimp [r]
    rw [sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  rw [← hs]
  have h := abs_sum_le_sum_abs (fun j => r j - a j) s
  simp only [hd, sum_sub_distrib (f := r)] at h
  linarith only [h, abs_sub_abs_le_abs_sub (∑ j ∈ s, r j) (∑ j ∈ s, a j)]

/-- No odd set of bounded coordinates can have both a small absolute sum
and a small total deficit from modulus one. -/
theorem abs_ge_deficit {q : ℕ} (a : Fin (2*q+1) → ℝ)
    (ha : ∀ j, |a j| ≤ 1) (i : Fin (2*q+1)) :
    |a i| - ((∑ j, (1-|a j|)) - (1-|a i|)) ≤ |∑ j, a j| := by
  have h := sign_card_bound a ha univ
  rw [card_fin] at h
  let k := (univ.filter fun j => 0 ≤ a j).card
  have h1 : 1 ≤ |2 * (k : ℝ) - ((2*q+1 : ℕ) : ℝ)| := by
    push_cast
    rcases le_or_gt k q with hq | hq
    · have h' : (k : ℝ) ≤ q := by exact_mod_cast hq
      exact le_trans (by linarith only [h'] : (1:ℝ) ≤ -(2 * (k:ℝ) - (2 * q + 1))) (neg_le_abs _)
    · have h' : (q : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hq
      exact le_trans (by linarith only [h'] : (1:ℝ) ≤ 2 * (k:ℝ) - (2 * q + 1)) (le_abs_self _)
  linarith only [h1.trans h]

/-- The minimality hypothesis is retained for the application to the
largest transverse coordinate. Balance itself needs only the strict bound. -/
theorem split_equiv {q : ℕ} (a b : Fin (2*q+1) → ℝ)
    (hu : ∀ i, (a i)^2+(b i)^2=1) (i : Fin (2*q+1))
    (_hc : ∀ j, |a i| ≤ |a j|)
    (hbal : |∑ j, a j| + |a i| + (∑ j, (1-|a j|)) - (1-|a i|) < 2) :
    ∃ e : Option (Fin q ⊕ Fin q) ≃ Fin (2*q+1), e none = i ∧
      (∀ j : Fin q, 0 ≤ a (e (some (.inl j)))) ∧
      (∀ j : Fin q, a (e (some (.inr j))) ≤ 0) := by
  have ha (j) : |a j| ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mp
    linarith only [hu j, sq_nonneg (b j)]
  let s := univ.erase i
  let P := s.filter fun j => 0 ≤ a j
  let N := s.filter fun j => ¬ 0 ≤ a j
  have hsize : s.card = 2*q := by
    dsimp [s]
    rw [card_erase_of_mem (mem_univ i), card_fin]
    omega
  have hsum : ∑ j ∈ s, a j = (∑ j, a j) - a i :=
    eq_sub_of_add_eq (sum_erase_add univ a (mem_univ i))
  have hd : (∑ j ∈ s, (1 - |a j|)) + (1 - |a i|) = ∑ j, (1 - |a j|) :=
    sum_erase_add univ (fun j => 1 - |a j|) (mem_univ i)
  have h : |2 * (P.card : ℝ) - ((2*q:ℕ) : ℝ)| < 2 := by
    have hr := sign_card_bound a ha s
    rw [hsum, hsize] at hr
    apply lt_of_le_of_lt hr
    linarith only [hd, hbal, abs_sub (∑ j, a j) (a i)]
  have hp : P.card = q := by
    push_cast at h
    obtain ⟨hl, hu'⟩ := abs_lt.mp h
    rcases lt_trichotomy P.card q with hq | hq | hq
    · have hq' : (P.card : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
      linarith only [hq', hl]
    · exact hq
    · have hq' : (q : ℝ) + 1 ≤ P.card := by exact_mod_cast Nat.succ_le_of_lt hq
      linarith only [hq', hu']
  have hn : N.card = q := by
    have hj : P.card + N.card = s.card :=
      card_filter_add_card_filter_not (fun j => 0 ≤ a j)
    omega
  let ep : Fin q ≃ ↥P := (equivFinOfCardEq hp).symm
  let en : Fin q ≃ ↥N := (equivFinOfCardEq hn).symm
  let f : Option (Fin q ⊕ Fin q) → Fin (2*q+1)
    | none => i
    | some (.inl j) => ep j
    | some (.inr j) => en j
  have hf : Function.Surjective f := by
    intro j
    by_cases hj : j = i
    · exact ⟨none, hj.symm⟩
    have hs : j ∈ s := mem_erase.mpr ⟨hj, mem_univ _⟩
    by_cases hpos : 0 ≤ a j
    · let x : ↥P := ⟨j, mem_filter.mpr ⟨hs, hpos⟩⟩
      refine ⟨some (.inl (ep.symm x)), ?_⟩
      exact congrArg Subtype.val (ep.apply_symm_apply x)
    · let x : ↥N := ⟨j, mem_filter.mpr ⟨hs, hpos⟩⟩
      refine ⟨some (.inr (en.symm x)), ?_⟩
      exact congrArg Subtype.val (en.apply_symm_apply x)
  have hb : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, ?_⟩
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨Equiv.ofBijective f hb, rfl, ?_, ?_⟩
  · intro j
    exact (mem_filter.mp (ep j).property).2
  · intro j
    exact (not_le.mp (mem_filter.mp (en j).property).2).le

end Distinctions
