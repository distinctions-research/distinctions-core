module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Two deletions, pp. 2–3. Saving one dimension

Use the paper's closed directional definition of the core. Points are linear
forms on the space of directions, with separate labels even at coincident
locations. We give a direct linear-dependence proof of the rank saving,
avoiding geometric separation and all assumptions of general position.

The critical hypergraph interface follows XunDi Bai's
`Gtorens/tuza-set-pair-lean`, `SetPair.vmax_three`. We only use an explicit
hypothesis on possible cardinalities in the final upper bound.
-/

noncomputable section
namespace Distinctions.TwoDeletions
open Finset

variable {I V : Type} [Fintype V]

abbrev Point (I : Type) := (I → ℝ) →ₗ[ℝ] ℝ

def hits (X : V → Point I) (u : I → ℝ) : Finset V :=
  univ.filter fun i => 0 ≤ X i u

@[simp] theorem mem_hits {X : V → Point I} {u : I → ℝ} {i : V} :
    i ∈ hits X u ↔ 0 ≤ X i u := by simp [hits]

/-- The zero direction enforces the necessary cardinality bound.
For positive dimension it is redundant. -/
def Minimal (X : V → Point I) (k : ℕ) : Prop :=
  (∀ u, k ≤ (hits X u).card) ∧
    ∀ i, ∃ u, i ∈ hits X u ∧ (hits X u).card = k

/-- Exact-depth witnesses are equivalent to failure after any single erasure. -/
theorem minimal_iff [DecidableEq V] (X : V → Point I) (k : ℕ) :
    Minimal X k ↔ (∀ u, k ≤ (hits X u).card) ∧
      ∀ i, ∃ u, ((hits X u).erase i).card < k := by
  constructor
  · rintro ⟨h, hw⟩
    refine ⟨h, fun i => ?_⟩
    obtain ⟨u, hi, hk⟩ := hw i
    exact ⟨u, (card_erase_lt_of_mem hi).trans_eq hk⟩
  · rintro ⟨h, hw⟩
    refine ⟨h, fun i => ?_⟩
    obtain ⟨u, hu⟩ := hw i
    have := h u
    by_cases hi : i ∈ hits X u
    · rw [card_erase_of_mem hi] at hu
      exact ⟨u, hi, by omega⟩
    · rw [erase_eq_of_notMem hi] at hu
      omega

/-- The paper's f(d,t) is the greatest element of this set. -/
def coreSizes (d t : ℕ) : Set ℕ :=
  {n | ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (X : V → Point I),
    Fintype.card I = d ∧ Fintype.card V = n ∧ Minimal X (t+1)}

def Transversal {V : Type} (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, x ∈ S

structure Critical {V : Type} [DecidableEq V] (H : Finset (Finset V)) (k : ℕ) : Prop where
  exists_eq : ∃ S, Transversal H S ∧ S.card = k
  le_card : ∀ S, Transversal H S → k ≤ S.card
  erase : ∀ e ∈ H, ∃ S, Transversal (H.erase e) S ∧ S.card < k

def criticalSizes (r k : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : DecidableEq V) (H : Finset (Finset V)), Critical H k ∧
    (∀ e ∈ H, e.card ≤ r) ∧ (H.biUnion id).card = n}

private theorem minimal_subset {A : Type} [DecidableEq A] (s : Finset A)
    (P : Finset A → Prop) (hs : P s) :
    ∃ e ⊆ s, P e ∧ ∀ i ∈ e, ¬ P (e.erase i) := by
  classical
  obtain ⟨e, he, hmin⟩ := exists_min_image (s.powerset.filter P) card
    ⟨s, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hs⟩⟩
  obtain ⟨he', hp⟩ := mem_filter.mp he
  have heS := mem_powerset.mp he'
  refine ⟨e, heS, hp, fun i hi h => ?_⟩
  exact not_le_of_gt (card_erase_lt_of_mem hi) (hmin _
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans heS), h⟩))

private theorem weighted_neg {A : Type} [Fintype A]
    (u : A → I → ℝ) (g : A → ℝ) (f : Point I)
    (hp : ∃ i, 0 < g i) (hf : ∀ i, 0 < g i → f (u i) < 0) :
    f (∑ i, max (g i) 0 • u i) < 0 := by
  obtain ⟨i, hi⟩ := hp
  rw [map_sum]
  apply lt_of_lt_of_eq _ (sum_const_zero : (∑ _ : A, (0:ℝ)) = 0)
  apply sum_lt_sum
  · intro j _
    rw [map_smul, smul_eq_mul]
    by_cases h : 0 < g j
    · rw [max_eq_left h.le]
      exact (mul_neg_of_pos_of_neg h (hf j h)).le
    · rw [max_eq_right (le_of_not_gt h), zero_mul]
  · refine ⟨i, mem_univ _, ?_⟩
    rw [map_smul, smul_eq_mul, max_eq_left hi.le]
    exact mul_neg_of_pos_of_neg hi (hf i hi)

omit [Fintype V] in
/-- When each direction is negative on all but possibly its own label
of a covering set, a common strictly missed label forces independence.
A signed relation gives two equal positive sums. At every covered label
one of those sums must be strictly negative. -/
private theorem independent {A : Type} [Fintype A]
    (X : V → Point I) (e : Finset V) (cover : ∀ u, ∃ j ∈ e, 0 ≤ X j u)
    (l : A → V) (inj : Function.Injective l) (u : A → I → ℝ)
    (off : ∀ i, ∀ j ∈ e, j ≠ l i → X j (u i) < 0)
    (z : V) (miss : ∀ i, X z (u i) < 0) :
    LinearIndependent ℝ u := by
  apply Classical.byContradiction; intro hn
  obtain ⟨g, hsum, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  have heq : (∑ j, max (g j) 0 • u j) = ∑ j, max (-g j) 0 • u j := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    convert hsum using 1
    apply sum_congr rfl
    intro j _
    rw [← sub_smul]
    congr 1
    rcases le_total 0 (g j) with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hz : X z (∑ j, max (g j) 0 • u j) < 0 := by
    rcases lt_or_gt_of_ne hi with h|h
    · rw [heq]
      exact weighted_neg u (fun j => -g j) _ ⟨i, neg_pos.mpr h⟩ (fun j _ => miss j)
    · exact weighted_neg u g _ ⟨i, h⟩ (fun j _ => miss j)
  have hp : ∃ j, 0 < g j := by
    apply Classical.byContradiction; intro h
    simp [fun j => max_eq_right (le_of_not_gt (fun hpos => h ⟨j, hpos⟩) : g j ≤ 0)] at hz
  have hm : ∃ j, 0 < -g j := by
    rw [heq] at hz
    apply Classical.byContradiction; intro h
    have h' : ∀ j, -g j ≤ 0 := fun j => le_of_not_gt (fun hpos => h ⟨j, hpos⟩)
    simp [fun j => max_eq_right (h' j)] at hz
  obtain ⟨j, hj, hge⟩ := cover (∑ i, max (g i) 0 • u i)
  by_cases hj' : ∃ i, 0 < g i ∧ j = l i
  · obtain ⟨i, hi', hji⟩ := hj'
    rw [heq] at hge
    exact (not_lt_of_ge hge) (weighted_neg u (fun a => -g a) _ hm
      (fun a ha => off a j hj (fun h => by
        have hia := inj (hji.symm.trans h)
        subst a
        exact not_le_of_gt (neg_pos.mp ha) hi'.le)))
  · exact (not_lt_of_ge hge) (weighted_neg u g _ hp
      (fun a ha => off a j hj (fun h => hj' ⟨a, ha, h⟩)))

variable [Fintype I] [DecidableEq V]

private theorem missed {A : Type} [Fintype A] (f : A → Finset V) (k : ℕ)
    (hf : ∀ i, (f i).card ≤ k) (h : Fintype.card A * k < Fintype.card V) :
    ∃ z, ∀ i, z ∉ f i := by
  apply Classical.byContradiction; intro hn
  have hs : (univ : Finset V) ⊆ univ.biUnion f := by
    intro z _
    apply Classical.byContradiction; intro hz
    exact hn ⟨z, fun i hi => hz (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)⟩
  have hh := (card_le_card hs).trans (card_biUnion_le_card_mul univ f k (fun i _ => hf i))
  simp only [card_univ] at hh
  exact not_le_of_gt h hh

/-- For every surviving cover there is a team of ≤ d survivors hitting
all prescribed depth-k witnesses. -/
theorem small_team (X : V → Point I) (s : Finset V)
    (cover : ∀ u, ∃ j ∈ s, 0 ≤ X j u) {k : ℕ} (w : V → I → ℝ)
    (hw : ∀ i, (hits X (w i)).card = k)
    (large : (Fintype.card I + 1) * k < Fintype.card V) :
    ∃ e ⊆ s, e.card ≤ Fintype.card I ∧ ∀ i, ∃ j ∈ e, 0 ≤ X j (w i) := by
  classical
  obtain ⟨e, hes, hc, hmin⟩ := minimal_subset s
    (fun e => ∀ u, ∃ j ∈ e, 0 ≤ X j u) cover
  have he : e.card ≤ Fintype.card I + 1 := by
    apply Classical.byContradiction; intro hn
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < e.card by omega)
    have hw' : ∀ i : ↥(e.erase z), ∃ u, ∀ j ∈ e, j ≠ i.val → X j u < 0 := by
      intro i
      apply Classical.byContradiction; intro hh
      apply hmin i.val (mem_erase.mp i.property).2
      intro u
      apply Classical.byContradiction; intro hh'
      apply hh
      refine ⟨u, fun j hj hij => lt_of_not_ge (fun h => ?_)⟩
      exact hh' ⟨j, mem_erase.mpr ⟨hij,hj⟩, h⟩
    choose u hu using hw'
    have hl := (independent X e hc Subtype.val Subtype.val_injective u hu z
      (fun i => hu i z hz (mem_erase.mp i.property).1.symm)).fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe, card_erase_of_mem hz] at hl
    omega
  by_cases h : e.card ≤ Fintype.card I
  · exact ⟨e, hes, h, fun i => hc (w i)⟩
  apply Classical.byContradiction; intro hn
  have hw' : ∀ i : e, ∃ v, ∀ j ∈ e, j ≠ i.val → X j (w v) < 0 := by
    intro i
    apply Classical.byContradiction; intro hh
    apply hn
    refine ⟨e.erase i.val, (erase_subset _ _).trans hes, ?_, ?_⟩
    · rw [card_erase_of_mem i.property]
      omega
    · intro v
      apply Classical.byContradiction; intro hh'
      apply hh
      refine ⟨v, fun j hj hij => lt_of_not_ge (fun h' => ?_)⟩
      exact hh' ⟨j, mem_erase.mpr ⟨hij,hj⟩, h'⟩
  choose v hv using hw'
  obtain ⟨z, hz⟩ := missed (fun i : e => hits X (w (v i))) k (fun i => (hw _).le)
    (by rw [Fintype.card_coe]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ he) large)
  have hl := (independent X e hc Subtype.val Subtype.val_injective (w ∘ v) hv z
    (fun i => lt_of_not_ge (fun h' => hz i (mem_hits.mpr h')))).fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe] at hl
  exact h hl

/-- The rank reduction holds for any tolerance. No critical-hypergraph
estimate is required for this step. -/
theorem reduction {d t n : ℕ} (hn : n ∈ coreSizes d t) :
    n ≤ (d+1)*(t+1) ∨ n ∈ criticalSizes d (t+1) := by
  classical
  obtain ⟨I, V, iI, iV, X, rfl, rfl, h, hw⟩ := hn
  by_cases hsmall : Fintype.card V ≤ (Fintype.card I + 1) * (t+1)
  · exact .inl hsmall
  right
  choose w hw1 hw2 using hw
  let H := (univ : Finset V).powerset.filter fun e =>
    e.card ≤ Fintype.card I ∧ ∀ i, ∃ j ∈ e, 0 ≤ X j (w i)
  have lower : ∀ S, Transversal H S → t+1 ≤ S.card := by
    intro S hS
    apply Classical.byContradiction
    intro hs
    have hc : ∀ u, ∃ j ∈ univ \ S, 0 ≤ X j u := by
      intro u
      apply Classical.byContradiction
      intro hn
      apply hs
      refine (h u).trans (card_le_card ?_)
      intro j hj
      apply Classical.byContradiction
      intro hjs
      exact hn ⟨j, mem_sdiff.mpr ⟨mem_univ _, hjs⟩, mem_hits.mp hj⟩
    obtain ⟨e, he, hd, hh⟩ := small_team X _ hc w hw2 (lt_of_not_ge hsmall)
    obtain ⟨x, hx, hxs⟩ := hS e (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), hd, hh⟩)
    exact (mem_sdiff.mp (he hx)).2 hxs
  obtain ⟨G, hg, hl, hm⟩ := minimal_subset H
    (fun G => ∀ S, Transversal G S → t+1 ≤ S.card) lower
  have ht : ∀ i, Transversal G (hits X (w i)) := by
    intro i e he
    obtain ⟨j, hj, hx⟩ := (mem_filter.mp (hg he)).2.2 i
    exact ⟨j, hj, mem_hits.mpr hx⟩
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  refine ⟨V, inferInstance, G, ⟨⟨_, ht v, hw2 v⟩, hl, ?_⟩,
    fun e he => (mem_filter.mp (hg he)).2.1, ?_⟩
  · intro e he
    apply Classical.byContradiction
    intro hnone
    exact hm e he (fun S hs => le_of_not_gt (fun hlt => hnone ⟨S, hs, hlt⟩))
  · rw [← card_univ]
    congr 1
    apply eq_univ_of_forall
    intro i
    apply Classical.byContradiction
    intro hi
    have hh : Transversal G ((hits X (w i)).erase i) := by
      intro e he
      obtain ⟨j, hj, hji⟩ := ht i e he
      exact ⟨j, hj, mem_erase.mpr ⟨fun heq =>
        hi (mem_biUnion.mpr ⟨e, he, heq ▸ hj⟩), hji⟩⟩
    exact not_le_of_gt ((card_erase_lt_of_mem (hw1 i)).trans_eq (hw2 i)) (hl _ hh)

end Distinctions.TwoDeletions
