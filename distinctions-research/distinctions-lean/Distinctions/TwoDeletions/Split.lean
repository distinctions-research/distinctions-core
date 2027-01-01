module

public import Distinctions.TwoDeletions.Optimum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Two deletions, pp. 4–5. Splitting the first column

This variant uses integer coefficients. For a anchors and r ordinary
columns, set p = r + 1. The base score of a pair S is the sum inside S
minus 200p times the sum outside. An ordinary slot adds yⱼ. Each of the
two split slots subtracts the sum of the yⱼ and adds 20p times the
difference of its two anchor coordinates, with opposite signs.
-/

noncomputable section
namespace Distinctions.TwoDeletions.Split
open Finset

variable {a r : ℕ}

abbrev Pair (a : ℕ) := ↥((univ : Finset (Fin a)).powersetCard 2)

theorem pair_card (S : Pair a) : S.val.card = 2 :=
  (mem_powersetCard.mp S.property).2

abbrev Slot (S : Pair a) (r : ℕ) := Fin r ⊕ ↥S.val
abbrev Label (a r : ℕ) := Fin a ⊕ (Σ S : Pair a, Slot S r)
abbrev Coord (a r : ℕ) := Fin a ⊕ Fin r

theorem count (a r : ℕ) : Fintype.card (Label a r) = a + a.choose 2 * (r+2) := by
  simp [Label, Slot, Fintype.card_sigma, Fintype.card_coe, pair_card, Pair,
    card_powersetCard]

def base (S : Pair a) (p : ℝ) (u : Fin a → ℝ) : ℝ :=
  (∑ i ∈ S.val, u i) - 200*p*(∑ i ∈ univ \ S.val, u i)

def value (S : Pair a) (p : ℝ) (u : Fin a → ℝ) (y : Fin r → ℝ) : Slot S r → ℝ
  | .inl j => base S p u + y j
  | .inr i => base S p u - (∑ j, y j) + 20*p*(2*u i.val - ∑ j ∈ S.val, u j)

private def projA (i : Fin a) : Point (Coord a r) := LinearMap.proj (.inl i)
private def projY (j : Fin r) : Point (Coord a r) := LinearMap.proj (.inr j)

private def baseForm (S : Pair a) (p : ℝ) : Point (Coord a r) :=
  (∑ i ∈ S.val, projA i) - (200*p) • (∑ i ∈ univ \ S.val, projA i)

def forms (a r : ℕ) : Label a r → Point (Coord a r)
  | .inl i => projA i
  | .inr ⟨S, .inl j⟩ => baseForm S (r+1) + projY j
  | .inr ⟨S, .inr i⟩ =>
    baseForm S (r+1) - (∑ j, projY j) +
      (20*((r:ℝ)+1)) • ((2:ℝ) • projA i.val - ∑ j ∈ S.val, projA j)

theorem slot_eval (u : Fin a → ℝ) (y : Fin r → ℝ) (S : Pair a) (l : Slot S r) :
    forms a r (.inr ⟨S, l⟩) (Sum.elim u y) = value S (r+1) u y l := by
  cases l <;> simp [forms, baseForm, projA, projY, LinearMap.sum_apply, value, base]

private theorem one_slot (S : Pair a) (u : Fin a → ℝ) (y : Fin r → ℝ)
    (hb : 0 ≤ base S (r+1) u) : ∃ l : Slot S r, 0 ≤ value S (r+1) u y l := by
  by_cases h : ∃ j, 0 ≤ y j
  · obtain ⟨j, hj⟩ := h
    exact ⟨.inl j, add_nonneg hb hj⟩
  have hy : ∑ j, y j ≤ 0 := sum_nonpos (fun i _ => (lt_of_not_ge
    (fun h' => h ⟨i,h'⟩)).le)
  obtain ⟨i, hi, hmax⟩ := exists_max_image S.val u (card_pos.mp (by rw [pair_card]; decide))
  have hs := sum_le_card_nsmul _ _ _ hmax
  rw [pair_card, two_nsmul] at hs
  refine ⟨.inr ⟨i,hi⟩, add_nonneg (sub_nonneg.mpr (hy.trans hb)) ?_⟩
  exact mul_nonneg (by positivity) (by linarith)

private theorem good_pair (u : Fin a → ℝ) (m : Fin a) (hm : ∀ i, u m ≤ u i)
    (hm' : u m < 0) (S : Pair a) (hne : m ∉ S.val)
    (hc : ∀ i, 0 ≤ u i → i ∈ S.val) (p : ℝ) (hp : 1 ≤ p) :
    0 ≤ base S p u := by
  have hs := card_nsmul_le_sum S.val u (u m) (fun i _ => hm i)
  rw [pair_card, two_nsmul] at hs
  have hx : m ∈ univ \ S.val := mem_sdiff.mpr ⟨mem_univ _, hne⟩
  have hn : ∑ i ∈ (univ \ S.val).erase m, u i ≤ 0 := by
    apply sum_nonpos
    intro i hi
    exact (lt_of_not_ge (fun h => (mem_sdiff.mp (mem_erase.mp hi).2).2 (hc i h))).le
  rw [sum_erase_eq_sub hx] at hn
  unfold base
  nlinarith only [hs, hm', hn, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp)
    (show ∑ i ∈ univ \ S.val, u i ≤ 0 by linarith)]

private def tag : Label a r → Fin a ⊕ Finset (Fin a)
  | .inl i => .inl i
  | .inr ⟨S, _⟩ => .inr S.val

/-- Choose three anchors including every nonnegative coordinate and
excluding a minimum. Each negative member of the triple can be replaced
by a slot of the complementary pair in the triple. -/
theorem cover (ha : 4 ≤ a) (u : Fin a → ℝ) (y : Fin r → ℝ) :
    3 ≤ (hits (forms a r) (Sum.elim u y)).card := by
  let b := univ.filter fun i => 0 ≤ u i
  by_cases hb : 3 ≤ b.card
  · exact hb.trans (card_le_card_of_injOn Sum.inl
      (fun i hi => mem_hits.mpr (mem_filter.mp hi).2) (fun _ _ _ _ => Sum.inl.inj))
  obtain ⟨m, hm, hm'⟩ := exists_min_image univ u (by
    apply card_pos.mp; rw [card_univ, Fintype.card_fin]; omega)
  have hneg : u m < 0 := by
    apply lt_of_not_ge
    intro h
    have be : b = univ := eq_univ_of_forall (fun i => mem_filter.mpr
      ⟨mem_univ _, h.trans (hm' i (mem_univ _))⟩)
    rw [be, card_univ, Fintype.card_fin] at hb
    omega
  have hs : b ⊆ univ.erase m := by
    intro i hi
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro h
    subst i
    exact not_le_of_gt hneg (mem_filter.mp hi).2
  obtain ⟨s, hbs, hsm, h3⟩ := exists_subsuperset_card_eq hs (show b.card ≤ 3 by omega)
    (by rw [card_erase_of_mem hm, card_univ, Fintype.card_fin]; omega)
  have assign : ∀ i : s, ∃ x ∈ hits (forms a r) (Sum.elim u y),
      tag x = .inl i.val ∨ tag x = .inr (s.erase i.val) := by
    intro i
    by_cases hi : 0 ≤ u i.val
    · exact ⟨.inl i.val, mem_hits.mpr hi, .inl rfl⟩
    let S : Pair a := ⟨s.erase i.val, mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem i.property, h3]⟩⟩
    have h0 : 0 ≤ base S (r+1) u := by
      apply good_pair u m (fun j => hm' j (mem_univ _)) hneg
      · intro h
        exact not_mem_erase m univ (hsm (mem_erase.mp h).2)
      · intro j hj
        exact mem_erase.mpr ⟨fun he => hi (he ▸ hj), hbs (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
      · simp
    obtain ⟨l, hl⟩ := one_slot S u y h0
    refine ⟨.inr ⟨S,l⟩, mem_hits.mpr ?_, .inr rfl⟩
    rw [slot_eval]
    exact hl
  choose f hf ht using assign
  have inj : Function.Injective f := by
    intro i j hij
    have hi := ht i
    rw [hij] at hi
    rcases hi with hi|hi <;> rcases ht j with hj|hj <;> rw [hi] at hj
    · exact Subtype.ext (Sum.inl.inj hj)
    · contradiction
    · contradiction
    · apply Subtype.ext
      apply Classical.byContradiction
      intro h
      have hx := Sum.inr.inj hj
      exact not_mem_erase i.val s (hx.symm ▸ mem_erase.mpr ⟨h, i.property⟩)
  have hh := card_le_card_of_injOn (s := univ) f (fun i _ => hf i) inj.injOn
  rwa [card_univ, Fintype.card_coe, h3] at hh

end Distinctions.TwoDeletions.Split
