module

public import Distinctions.TwoDeletions.Optimum

@[expose] public section

/-!
# Two deletions. A small-rank argument independent of Bai's theorem

For every edge Aᵢ of a critical hypergraph with transversal number three,
choose a two-label transversal Bᵢ of the remaining edges. The pairs Bᵢ
are distinct. View them as edges of a simple graph on U, their union.

Write Wᵢ = Aᵢ ∩ U. It avoids Bᵢ but meets every other pair. The vertices
outside U contribute at most the sum of the deficits d − |Wᵢ|. These
lemmas bound the graph and its low-deficit contributions directly.
-/

namespace Distinctions.TwoDeletions
open Finset

structure Pairs (I V : Type) where
  A : I → Finset V
  B : I → Finset V
  two : ∀ i, (B i).card = 2
  avoid : ∀ i x, x ∈ A i → x ∉ B i
  meets : ∀ i j, i ≠ j → ∃ x ∈ A i, x ∈ B j

namespace Pairs

variable {I V : Type} [Fintype I] [DecidableEq V] (P : Pairs I V)

def U := univ.biUnion P.B

def W (i : I) := P.A i ∩ P.U

def outside (i : I) := P.A i \ P.U

def size := (univ.biUnion P.A).card

def fan (C : Finset I) (x : V) := C.filter (fun i => x ∈ P.B i)

theorem B_sub (i : I) : P.B i ⊆ P.U :=
  fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

theorem W_sub (i : I) : P.W i ⊆ P.U := inter_subset_right

theorem avoids (i : I) {x : V} (hx : x ∈ P.B i) : x ∉ P.W i :=
  fun h => P.avoid i x (mem_inter.mp h).1 hx

theorem hit (i j : I) (hne : i ≠ j) : ∃ x ∈ P.W i, x ∈ P.B j := by
  obtain ⟨x,hx,hy⟩ := P.meets i j hne
  exact ⟨x,mem_inter.mpr ⟨hx,P.B_sub j hy⟩,hy⟩

omit [Fintype I] [DecidableEq V] in
theorem B_inj : Function.Injective P.B := by
  intro i j h
  apply Classical.byContradiction
  intro hn
  obtain ⟨x,hx,hy⟩ := P.meets i j hn
  exact P.avoid i _ hx (h.symm ▸ hy)

omit [Fintype I] in
theorem B_eq {i : I} {x y : V} (hx : x ∈ P.B i) (hy : y ∈ P.B i) (hne : x ≠ y) :
    P.B i = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  · rw [P.two,card_pair hne]

theorem split (i : I) : (P.W i).card + (P.outside i).card = (P.A i).card :=
  card_inter_add_card_sdiff _ _

theorem size_le : P.size ≤ P.U.card + ∑ i, (P.outside i).card := by
  have h : univ.biUnion P.A ⊆ P.U ∪ univ.biUnion P.outside := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    by_cases hx' : x ∈ P.U
    · exact mem_union_left _ hx'
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hx,hx'⟩⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

omit [Fintype I] in
/-- Counting edges through x is easy when a transversal avoids x.
Their other endpoints are then distinct members of the transversal. -/
theorem fan_cover {C : Finset I} {x : V} {D : Finset V} (hx : x ∉ D)
    (h : ∀ i ∈ C, ∃ y ∈ D, y ∈ P.B i) :
    (P.fan C x).card ≤ D.card := by
  classical
  have h' : ∀ i : P.fan C x, ∃ y ∈ D, y ∈ P.B i.val :=
    fun i => h _ (mem_filter.mp i.property).1
  choose f hf hB using h'
  let g : ↥(P.fan C x) → ↥D := fun i => ⟨f i,hf i⟩
  have hg : Function.Injective g := by
    intro i j he
    have he' : f i = f j := congrArg Subtype.val he
    have eq (k : P.fan C x) : P.B k.val = {x,f k} :=
      P.B_eq (mem_filter.mp k.property).2 (hB k) (fun hh => hx (hh.symm ▸ hf k))
    exact Subtype.ext (P.B_inj (by rw [eq i,eq j,he']))
  simpa using Fintype.card_le_of_injective g hg

variable [DecidableEq I]

/-- A pair through x can be exempted from the transversal requirement. -/
theorem fan_bound {i : I} {x : V} (hx : x ∈ P.B i) (C : Finset I) :
    (P.fan C x).card ≤ (P.W i).card + 1 := by
  have h := P.fan_cover (C := C.erase i) (P.avoids i hx)
    (fun j hj => P.hit i j (mem_erase.mp hj).1.symm)
  have hsub : P.fan C x ⊆ insert i (P.fan (C.erase i) x) := by
    intro j hj
    obtain ⟨hj',hx'⟩ := mem_filter.mp hj
    by_cases he : j = i
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨he,hj'⟩,hx'⟩)
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ h))

/-- Pairs whose witness meets the pair graph in at most two vertices. -/
def small := univ.filter (fun i => (P.W i).card ≤ 2)

omit [DecidableEq I] in
theorem small_iff {i : I} : i ∈ P.small ↔ (P.W i).card ≤ 2 := by simp [small]

theorem fan_small (x : V) : (P.fan P.small x).card ≤ 3 := by
  rcases (P.fan P.small x).eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  obtain ⟨hs,hx⟩ := mem_filter.mp hi
  exact (P.fan_bound hx _).trans (Nat.succ_le_succ (P.small_iff.mp hs))

theorem two_fans {e : I} {x y : V} (he : P.W e = {x,y}) :
    P.small ⊆ insert e (P.fan P.small x ∪ P.fan P.small y) := by
  intro i hi
  by_cases hei : i = e
  · exact mem_insert.mpr (.inl hei)
  obtain ⟨z,hz,hb⟩ := P.hit e i (Ne.symm hei)
  rw [he,mem_insert,mem_singleton] at hz
  apply mem_insert_of_mem
  rcases hz with rfl|rfl
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,hb⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hi,hb⟩)

end Pairs
end Distinctions.TwoDeletions
