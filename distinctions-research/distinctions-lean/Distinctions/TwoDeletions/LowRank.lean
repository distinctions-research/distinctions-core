module

public import Distinctions.TwoDeletions.SmallPairs

@[expose] public section

/-!
# Low ranks without external hypergraph estimates

In ranks two and three it suffices to prove the weaker upper bounds
9 and 12 on the number of nonisolated vertices, since the simplex
construction already supplies this many labels. This file does not
claim the exact hypergraph maxima in those ranks.
-/

namespace Distinctions.TwoDeletions
open Finset

namespace Pairs
variable {I V : Type} [Fintype I] [DecidableEq V] (P : Pairs I V)

theorem w_le {d : ℕ} (hr : ∀ i, (P.A i).card ≤ d) (i : I) : (P.W i).card ≤ d :=
  (card_le_card inter_subset_left).trans (hr i)

private theorem zero_case {d : ℕ} (hr : ∀ i, (P.A i).card ≤ d)
    {e : I} (he : (P.W e).card = 0) : P.size ≤ d := by
  have hsub : univ.biUnion P.A ⊆ P.A e := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    by_cases hei : e = i
    · exact hei.symm ▸ hi
    obtain ⟨y,hy,_⟩ := P.hit e i hei
    have := card_pos.mpr (show (P.W e).Nonempty from ⟨y,hy⟩)
    omega
  exact (card_le_card hsub).trans (hr _)

theorem dense_case {d : ℕ} (hr : ∀ i, (P.A i).card ≤ d)
    (hmin : ∀ i, d ≤ (P.W i).card) : P.size ≤ P.U.card := by
  have hsub : univ.biUnion P.A ⊆ P.U := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    have he : P.W i = P.A i :=
      eq_of_subset_of_card_le inter_subset_left ((hr i).trans (hmin i))
    exact P.W_sub i (he.symm ▸ hi)
  exact card_le_card hsub

private theorem star_arithmetic {d m : ℕ} (hd : d = 2 ∨ d = 3) (hm : m ≤ d+1) :
    m + 3 + (m * (d - max 1 (m-1)) + (d-1)) ≤ (d+1)*3 := by
  have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hd with rfl|rfl <;> rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

variable [DecidableEq I]

private theorem one_case {d : ℕ} (hd : d = 2 ∨ d = 3) (hr : ∀ i, (P.A i).card ≤ d)
    {e : I} (he : (P.W e).card = 1) (hmin : ∀ i, 1 ≤ (P.W i).card) :
    P.size ≤ (d+1)*3 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp he
  let C := univ.erase e
  have hx' : x ∈ P.W e := hx.symm ▸ mem_singleton_self x
  have star : ∀ i ∈ C, x ∈ P.B i := by
    intro i hi
    obtain ⟨z,hz,hb⟩ := P.hit e i (mem_erase.mp hi).1.symm
    rw [hx,mem_singleton] at hz
    exact hz ▸ hb
  have hfan : P.fan C x = C :=
    Finset.ext fun _ => ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,star _ h⟩⟩
  have hcard : ∀ i ∈ C, C.card ≤ (P.W i).card+1 := by
    intro i hi
    simpa only [hfan] using P.fan_bound (star _ hi) C
  have hm : C.card ≤ d+1 := by
    rcases C.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    exact (hcard i hi).trans (Nat.succ_le_succ (P.w_le hr i))
  have hsub : P.exterior e ⊆ C.biUnion (fun i => (P.B i).erase x) := by
    intro t ht
    obtain ⟨hu,hw,hb⟩ := P.exterior_spec.mp ht
    obtain ⟨i,hi,hbi⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨fun h => hb (h ▸ hbi),hi⟩,
      mem_erase.mpr ⟨fun h => hw (h.symm ▸ hx'),hbi⟩⟩
  have ht := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ 1
    (fun i hi => by rw [card_erase_of_mem (star i hi),P.two]))
  rw [Nat.mul_one] at ht
  have hout := sum_le_card_nsmul C (fun i => (P.outside i).card)
    (d - max 1 (C.card-1)) (by
      intro i hi
      change (P.outside i).card ≤ d - max 1 (C.card-1)
      have := hcard i hi
      have := hmin i
      have := P.split i
      have := hr i
      omega)
  rw [smul_eq_mul] at hout
  have hs := P.size_le
  rw [← sum_erase_add _ _ (mem_univ e),P.U_size e,he] at hs
  have ha := star_arithmetic hd hm
  have := P.split e
  have := hr e
  change (P.exterior e).card ≤ C.card at ht
  change P.size ≤ (P.exterior e).card + (1+2) +
    ((∑ i ∈ C, (P.outside i).card) + (P.outside e).card) at hs
  omega

private theorem two_case (hr : ∀ i, (P.A i).card ≤ 3)
    {e : I} (he : (P.W e).card = 2) (hmin : ∀ i, 2 ≤ (P.W i).card) :
    P.size ≤ 12 := by
  have hle : (∑ i, (P.outside i).card) ≤ P.small.card := by
    rw [small,card_filter]
    apply sum_le_sum
    intro i _
    have := hr i
    have := hmin i
    have := P.split i
    split <;> omega
  have hs := P.size_le
  rw [P.U_size e,he] at hs
  have ht := P.exterior_le (P.w_le hr) e
  by_cases h : 3 ≤ (P.exterior e).card
  · have := P.small_four he h
    omega
  · have := P.small_six he
    omega

theorem low_rank {d : ℕ} (hd : d = 2 ∨ d = 3) (hr : ∀ i, (P.A i).card ≤ d) :
    P.size ≤ (d+1)*3 := by
  rcases (univ : Finset I).eq_empty_or_nonempty with h|h
  · simp [size,h]
  obtain ⟨e,_,hmin⟩ := exists_min_image univ (fun i => (P.W i).card) h
  have hmin' : ∀ i, (P.W e).card ≤ (P.W i).card := fun i => hmin i (mem_univ _)
  have hw := P.w_le hr e
  by_cases h0 : (P.W e).card = 0
  · exact (P.zero_case hr h0).trans (by omega)
  by_cases h1 : (P.W e).card = 1
  · exact P.one_case hd hr h1 (fun i => h1 ▸ hmin' i)
  by_cases he : (P.W e).card = d
  · have hs := P.dense_case hr (fun i => he ▸ hmin' i)
    rw [P.U_size e] at hs
    have ht := P.exterior_le (P.w_le hr) e
    rcases hd with rfl|rfl <;> omega
  have hd3 : d = 3 := by omega
  subst d
  exact P.two_case hr (e := e) (by omega) (fun i => by have := hmin' i; omega)

end Pairs

/-- Deleting a single edge saves exactly one point of a minimum transversal.
Any smaller transversal would extend by a point of the deleted edge. -/
theorem Critical.pairs {V : Type} [DecidableEq V] {H : Finset (Finset V)}
    (hc : Critical H 3) : ∃ P : Pairs ↥H V, (∀ i, P.A i = i.val) ∧
      P.size = (H.biUnion id).card := by
  choose B hB hlt using fun i : H => hc.erase i.val i.property
  have hhit : ∀ i j : H, i ≠ j → ∃ x ∈ i.val, x ∈ B j := by
    intro i j hne
    exact hB j _ (mem_erase.mpr ⟨fun he => hne (Subtype.ext he),i.property⟩)
  have havoid : ∀ i : H, ∀ x ∈ i.val, x ∉ B i := by
    intro i x hx h
    apply not_le_of_gt (hlt i)
    apply hc.le_card
    intro e he
    by_cases heq : e = i.val
    · exact ⟨x,heq.symm ▸ hx,h⟩
    · exact hB i e (mem_erase.mpr ⟨heq,he⟩)
  have htwo : ∀ i : H, (B i).card = 2 := by
    intro i
    obtain ⟨S,hS,_⟩ := hc.exists_eq
    obtain ⟨x,hx,_⟩ := hS _ i.property
    have htr : Transversal H (insert x (B i)) := by
      intro e he
      by_cases heq : e = i.val
      · exact ⟨x,heq.symm ▸ hx,mem_insert_self ..⟩
      obtain ⟨y,hy,hy'⟩ := hB i e (mem_erase.mpr ⟨heq,he⟩)
      exact ⟨y,hy,mem_insert_of_mem hy'⟩
    have hge := (hc.le_card _ htr).trans (card_insert_le _ _)
    have := hlt i
    omega
  let P : Pairs ↥H V := ⟨Subtype.val,B,htwo,havoid,hhit⟩
  refine ⟨P,fun _ => rfl,?_⟩
  unfold Pairs.size
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i.val,i.property,hx⟩
  · intro h
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨⟨e,he⟩,mem_univ _,hx⟩

theorem small_critical_bound {d n : ℕ} (hd : d = 2 ∨ d = 3)
    (hn : n ∈ criticalSizes d 3) : n ≤ (d+1)*3 := by
  obtain ⟨V,dec,H,hc,hr,rfl⟩ := hn
  obtain ⟨P,hA,he⟩ := hc.pairs
  rw [← he]
  exact P.low_rank hd (fun i => by rw [hA]; exact hr _ i.property)

/-- The simplex is optimal for d = 1,2,3, without any external upper bound. -/
theorem small_exact {d : ℕ} (hd : 1 ≤ d) (h : d ≤ 3) :
    IsGreatest (coreSizes d 2) ((d+1)*3) := by
  refine ⟨repeated_simplex d 2,?_⟩
  intro n hn
  by_cases h1 : d = 1
  · subst d
    exact (dimension_one 2).2 hn
  rcases reduction hn with hs|hc
  · exact hs
  · exact small_critical_bound (by omega) hc

end Distinctions.TwoDeletions
