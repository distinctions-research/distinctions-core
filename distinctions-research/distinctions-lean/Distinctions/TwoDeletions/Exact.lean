module

public import Distinctions.TwoDeletions.Split

@[expose] public section

/-!
# Two deletions, p. 5. Witnesses and exact extremum

The integer witness directions avoid a perturbation argument. For a
target pair use a large positive amplitude n at both its anchors and −1
elsewhere. Double the selected anchor for a split target. For an ordinary
target, add 6(r+1)n to its column. All columns start at −6n.
-/

noncomputable section
namespace Distinctions.TwoDeletions
namespace Split
open Finset

variable {a r : ℕ} {n p : ℝ} {S : Pair a}

private def anchors (S : Pair a) (n : ℝ) (l : Slot S r) (i : Fin a) : ℝ :=
  if i ∈ S.val then
    n + match l with
    | .inl _ => 0
    | .inr j => if i = j.val then n else 0
  else -1

private def columns (n p : ℝ) (l : Slot S r) (j : Fin r) : ℝ :=
  (if Sum.inl j = l then 6*p*n else 0) - 6*n

private theorem anchor_bounds (hn : 1 ≤ n) (l : Slot S r) (i : Fin a) :
    -1 ≤ anchors S n l i ∧ anchors S n l i ≤ 2*n ∧
    (i ∈ S.val → n ≤ anchors S n l i) := by
  cases l <;> simp only [anchors] <;> split_ifs <;> constructor <;>
    first | linarith | (constructor <;> first | linarith | intro hi; first | contradiction | linarith)

private theorem sum_bounds (hn : 1 ≤ n) (l : Slot S r) (T : Pair a) :
    -2 ≤ ∑ i ∈ T.val, anchors S n l i ∧ (∑ i ∈ T.val, anchors S n l i) ≤ 4*n := by
  have lo := card_nsmul_le_sum T.val (anchors S n l) (-1)
    (fun i _ => (anchor_bounds hn l i).1)
  have hi := sum_le_card_nsmul T.val (anchors S n l) (2*n)
    (fun i _ => (anchor_bounds hn l i).2.1)
  rw [pair_card, two_nsmul] at lo hi
  constructor <;> linarith

private theorem outside_bound (hn : 1 ≤ n) (l : Slot S r) (T : Finset (Fin a)) :
    -(a:ℝ) ≤ ∑ i ∈ T, anchors S n l i := by
  have hc : T.card ≤ a := by simpa using card_le_univ T
  have hcr : (T.card:ℝ) ≤ a := by exact_mod_cast hc
  have lo := card_nsmul_le_sum T (anchors S n l) (-1)
    (fun i _ => (anchor_bounds hn l i).1)
  rw [nsmul_eq_mul] at lo
  linarith

private theorem base_bounds (hp : 1 ≤ p) (hn : 1 ≤ n) (he : n = 200*p*a)
    (l : Slot S r) (T : Pair a) :
    base T p (anchors S n l) ≤ 5*n ∧
    (T ≠ S → base T p (anchors S n l) ≤ 5*n - 200*p*n) := by
  have hu := (sum_bounds hn l T).2
  have hpp : 0 ≤ 200*p := by linarith
  unfold base
  constructor
  · have ho := outside_bound hn l (univ \ T.val)
    nlinarith only [hu, he, mul_le_mul_of_nonneg_left ho hpp]
  · intro ht
    obtain ⟨i, hi⟩ := sdiff_nonempty.mpr (show ¬ S.val ⊆ T.val from fun hs =>
      ht (Subtype.ext (eq_of_subset_of_card_le hs (by rw [pair_card, pair_card])).symm))
    have hi' := mem_sdiff.mp hi
    have hx : i ∈ univ \ T.val := mem_sdiff.mpr ⟨mem_univ _, hi'.2⟩
    have ho := outside_bound hn l ((univ \ T.val).erase i)
    rw [sum_erase_eq_sub hx] at ho
    have hlo := (anchor_bounds hn l i).2.2 hi'.1
    have h : n - a ≤ ∑ j ∈ univ \ T.val, anchors S n l j := by linarith
    nlinarith only [hu, he, mul_le_mul_of_nonneg_left h hpp]

private theorem other_pair (hp : p = (r:ℝ)+1) (hn : 1 ≤ n) (he : n = 200*p*a)
    (l : Slot S r) (T : Pair a) (ht : T ≠ S) (q : Slot T r) :
    value T p (anchors S n l) (columns n p l) q < 0 := by
  have hp1 : 1 ≤ p := by rw [hp]; simp
  have hpn : n ≤ p*n := by nlinarith
  have hp' : p ≤ p*n := by nlinarith
  have hb := (base_bounds hp1 hn he l T).2 ht
  cases q with
  | inl j =>
    simp only [value, columns]
    split <;> linarith
  | inr i =>
    have hy : -6*p*n ≤ ∑ j, columns n p l j := by
      have h := card_nsmul_le_sum univ (columns n p l) (-6*n) (by
        intro j _
        unfold columns
        split <;> linarith)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      nlinarith only [h, hn, congrArg (fun x : ℝ => x*n) hp]
    have hd : 2*anchors S n l i.val - (∑ j ∈ T.val, anchors S n l j) ≤ 4*n+2 := by
      linarith [(anchor_bounds hn l i.val).2.1, (sum_bounds hn l T).1]
    simp only [value]
    nlinarith only [hb, hy, hn, hp', hpn,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 20*p by linarith)]

private theorem same_pair (hp : p = (r:ℝ)+1) (hn : 1 ≤ n) (he : n = 200*p*a)
    (l q : Slot S r) (hq : q ≠ l) :
    value S p (anchors S n l) (columns n p l) q < 0 := by
  have hp1 : 1 ≤ p := by rw [hp]; simp
  have hpn : n ≤ p*n := by nlinarith
  have hb := (base_bounds hp1 hn he l S).1
  cases q with
  | inl j =>
    simp only [value, columns, ite_eq_right hq]
    linarith
  | inr i =>
    cases l with
    | inl j =>
      have hu : ∑ x ∈ S.val, anchors S n (Sum.inl j) x = 2*n := by
        rw [sum_congr rfl (g := fun _ => n) (fun x hx => by simp [anchors,hx]),
          sum_const, pair_card, two_nsmul]
        ring
      have hy : ∑ x, columns n p (S := S) (Sum.inl j) x = 6*n := by
        simp [columns, sum_sub_distrib, hp]
        ring
      simp only [value, hu, hy]
      have hi : anchors S n (Sum.inl j) i.val = n := by simp [anchors, i.property]
      rw [hi, sub_self, mul_zero]
      linarith
    | inr j =>
      have hij : i.val ≠ j.val := fun h => hq (congrArg Sum.inr (Subtype.ext h))
      have hu : ∑ x ∈ S.val, anchors S n (r := r) (Sum.inr j) x = 3*n := by
        rw [sum_congr rfl (g := fun x => n + if x = j.val then n else 0)
          (fun x hx => by simp [anchors,hx]), sum_add_distrib, sum_const,
          pair_card, two_nsmul]
        simp [j.property]
        ring
      have hy : ∑ x, columns n p (S := S) (r := r) (Sum.inr j) x = -(r:ℝ)*(6*n) := by
        simp [columns]
      have hi : anchors S n (r := r) (Sum.inr j) i.val = n := by
        simp [anchors, i.property, hij]
      simp only [value, hu, hy, hi]
      nlinarith only [hb, hn, hpn, congrArg (fun x : ℝ => x*n) hp]

private def team (S : Pair a) (l : Slot S r) : Finset (Label a r) :=
  insert (.inr ⟨S,l⟩) (S.val.image Sum.inl)

private theorem team_card (S : Pair a) (l : Slot S r) : (team S l).card = 3 := by
  unfold team
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inl_injective, pair_card]

/-- Every pair of anchors and one of its slots are precisely the
nonnegative labels of a concrete direction. -/
private theorem witness (ha : 4 ≤ a) (S : Pair a) (l : Slot S r) :
    ∃ w, hits (forms a r) w = team S l := by
  let p := (r:ℝ)+1
  let n := 200*p*a
  have hp : 1 ≤ p := by simp [p]
  have h4 : (4:ℝ) ≤ a := by exact_mod_cast ha
  have hn : 1 ≤ n := by unfold n; nlinarith
  let u := anchors S n l
  let y := columns n p l
  refine ⟨Sum.elim u y, eq_of_subset_of_card_le ?_ ?_⟩
  · rintro (i|⟨T,q⟩) hi
    · have h : 0 ≤ u i := mem_hits.mp hi
      have hS : i ∈ S.val := by
        apply Classical.byContradiction
        intro ho
        simp [u, anchors, ho] at h
        linarith
      exact mem_insert_of_mem (mem_image_of_mem _ hS)
    · have h := mem_hits.mp hi
      rw [slot_eval] at h
      by_cases ht : T = S
      · subst T
        by_cases hq : q = l
        · subst q
          exact mem_insert_self _ _
        · exact False.elim (not_le_of_gt (same_pair (p := p) rfl hn rfl l q hq) h)
      · exact False.elim (not_le_of_gt (other_pair (p := p) rfl hn rfl l T ht q) h)
  · rw [team_card]
    exact cover ha u y

theorem minimal (ha : 4 ≤ a) (r : ℕ) : Minimal (forms a r) 3 := by
  constructor
  · intro w
    have he : w = Sum.elim (fun i => w (.inl i)) (fun j => w (.inr j)) := by
      funext x
      cases x <;> rfl
    rw [he]
    exact cover ha _ _
  · have h : ∀ x : Label a r, ∃ S : Pair a, ∃ l : Slot S r, x ∈ team S l := by
      rintro (i|⟨S,l⟩)
      · obtain ⟨s, hi, _, hs⟩ := exists_subsuperset_card_eq
          (subset_univ ({i} : Finset (Fin a))) (show ({i} : Finset (Fin a)).card ≤ 2 by simp)
          (by rw [card_univ, Fintype.card_fin]; omega)
        let T : Pair a := ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs⟩⟩
        have hi' : i ∈ T.val := hi (mem_singleton_self i)
        exact ⟨T, .inr ⟨i,hi'⟩, mem_insert_of_mem (mem_image_of_mem _ hi')⟩
      · exact ⟨S,l,mem_insert_self _ _⟩
    intro x
    obtain ⟨S,l,hx⟩ := h x
    obtain ⟨w,hw⟩ := witness ha S l
    exact ⟨w, by rwa [hw], by rw [hw,team_card]⟩

/-- Anchor forms are projections. For a slot, the direction witnessing
any other slot of the same pair evaluates strictly negatively on it. -/
theorem forms_nonzero (ha : 4 ≤ a) (r : ℕ) : ∀ i, forms a r i ≠ 0 := by
  rintro (i|⟨S,l⟩) he
  · have h := congrArg (fun f : Point (Coord a r) => f (fun _ => 1)) he
    exact one_ne_zero (show (1 : ℝ) = 0 from h)
  · obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
      (show ({l} : Finset (Slot S r)).card < (univ : Finset (Slot S r)).card by
        simp [Slot, Fintype.card_coe, pair_card])
    have hne : l ≠ q := fun heq => hq (mem_singleton.mpr heq.symm)
    obtain ⟨w,hw⟩ := witness ha S q
    have hh : Sum.inr ⟨S,l⟩ ∈ hits (forms a r) w := mem_hits.mpr (by rw [he]; simp)
    rw [hw] at hh
    simp [team,hne] at hh

end Split

/-- For every admissible anchor count, including the optimizer for d ≥ 4. -/
theorem split_lower_nonzero {d a : ℕ} (ha : 4 ≤ a) (had : a ≤ d) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (F : V → Point I),
      Fintype.card I = d ∧ Fintype.card V = sizeAt d a ∧
      Minimal F 3 ∧ ∀ i, F i ≠ 0 := by
  refine ⟨Split.Coord a (d-a), Split.Label a (d-a), inferInstance, inferInstance,
    Split.forms a (d-a), ?_, ?_, Split.minimal ha _, Split.forms_nonzero ha _⟩
  · simp only [Split.Coord, Fintype.card_sum, Fintype.card_fin]
    omega
  · rw [Split.count, sizeAt, show d-a+2 = d+2-a by omega]

theorem split_lower {d a : ℕ} (ha : 4 ≤ a) (had : a ≤ d) :
    sizeAt d a ∈ coreSizes d 2 := by
  obtain ⟨I,V,fi,fv,F,hi,hv,hm,_⟩ := split_lower_nonzero ha had
  exact ⟨I,V,fi,fv,F,hi,hv,hm⟩

/-- Either optimal construction avoids the origin in positive dimension. -/
theorem nonzero_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (F : V → Point I),
      Fintype.card I = d ∧ Fintype.card V = bound d ∧
      Minimal F 3 ∧ ∀ i, F i ≠ 0 := by
  by_cases h : sizeAt d (optimum d) ≤ 3*(d+1)
  · rw [bound, max_eq_left h, Nat.mul_comm 3]
    exact repeated_simplex_nonzero hd 2
  rw [bound, max_eq_right (le_of_not_ge h)]
  have hd4 : 4 ≤ d := by
    apply Classical.byContradiction
    intro h4
    have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with he|he|he <;> subst d <;> exact h (by decide)
  apply split_lower_nonzero <;> unfold optimum <;> omega

/-- Attainment uses no external result. -/
theorem lower {d : ℕ} (hd : 1 ≤ d) : bound d ∈ coreSizes d 2 := by
  obtain ⟨I,V,fi,fv,F,hi,hv,hm,_⟩ := nonzero_lower hd
  exact ⟨I,V,fi,fv,F,hi,hv,hm⟩

/-- The exact two-deletion formula for the closed directional core.
Only ranks ≥ 2 need Bai's critical hypergraph theorem. -/
theorem exact_two {d : ℕ} (hd : 1 ≤ d) (bai : 2 ≤ d → VmaxThree d) :
    IsGreatest (coreSizes d 2)
      (max (3*(d+1)) (optimum d + (d+2-optimum d) * (optimum d).choose 2)) := by
  rw [Nat.mul_comm (d+2-optimum d)]
  change IsGreatest (coreSizes d 2) (bound d)
  refine ⟨lower hd, ?_⟩
  intro n hn
  by_cases h2 : 2 ≤ d
  · exact upper h2 (bai h2) hn
  have he : d = 1 := by omega
  subst d
  exact (dimension_one 2).2 hn |>.trans (by decide)

-- Values displayed in the table on page 1. This checks the arithmetic
-- of the formula independently of the external hypergraph statement.
theorem table : [1,2,3,4,5,6,10,30].map bound = [6,9,12,16,25,36,120,2332] := by
  decide

end Distinctions.TwoDeletions
