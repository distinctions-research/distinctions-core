module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
C07. A square array of support sets, with rows indexed by physical
outputs and columns indexed by logical inputs. The finite statements
below take the dimension inequality (Hall) and the equal-or-disjoint
property as hypotheses. No communication graph and no assignment of
partners is part of the data.
-/
namespace SupportBlocks
open Finset

abbrev Rows (n : ℕ) := Fin n → Finset (Fin n)

variable {n : ℕ}

def Hall (f : Rows n) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ (S.biUnion f).card

/-- Every pair of supports with a common input coincides. -/
def Blocks (f : Rows n) : Prop :=
  ∀ i j x, x ∈ f i → x ∈ f j → f i = f j

/-- Rows carrying at least one member of T. -/
def hits (f : Rows n) (T : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ x ∈ T, x ∈ f i

def copies (f : Rows n) (T : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => f i = T

variable {f g : Rows n}

theorem mem_hits {i : Fin n} {T : Finset (Fin n)} :
    i ∈ hits f T ↔ ∃ x ∈ T, x ∈ f i := by
  simp [hits]

theorem mem_copies {i : Fin n} {T : Finset (Fin n)} :
    i ∈ copies f T ↔ f i = T := by
  simp [copies]

/-- Hall on outputs entails the dual Hall inequality on inputs.
No intersection or degree condition is used. -/
theorem dual_hall (hf : Hall f) (T : Finset (Fin n)) :
    T.card ≤ (hits f T).card := by
  have hsub : (hits f T)ᶜ.biUnion f ⊆ Tᶜ := by
    intro x hx
    obtain ⟨i,hi,hix⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr fun h => mem_compl.mp hi (mem_hits.mpr ⟨x,h,hix⟩)
  have h := le_trans (hf (hits f T)ᶜ) (card_le_card hsub)
  have hn := card_le_univ T
  rw [card_compl, card_compl] at h
  omega

theorem row_nonempty (hf : Hall f) (i : Fin n) : (f i).Nonempty := by
  have h := hf {i}
  simpa [card_pos] using h

theorem all_inputs (hf : Hall f) (x : Fin n) : ∃ i, x ∈ f i := by
  have h := dual_hall hf {x}
  rw [card_singleton] at h
  obtain ⟨i,hi⟩ := card_pos.mp h
  exact ⟨i,by simpa using mem_hits.mp hi⟩

theorem copies_upper (hf : Hall f) (T : Finset (Fin n)) :
    (copies f T).card ≤ T.card := by
  apply le_trans (hf _)
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  rwa [← mem_copies.mp hi]

/-- A row and its output class have the same size at *any* degree. -/
theorem balanced (hf : Hall f) (bf : Blocks f) (i : Fin n) :
    (copies f (f i)).card = (f i).card := by
  apply le_antisymm (copies_upper hf _)
  apply le_trans (dual_hall hf _)
  apply card_le_card
  intro j hj
  obtain ⟨x,hi,hj'⟩ := mem_hits.mp hj
  exact mem_copies.mpr (bf j i x hj' hi)

theorem twins (hf : Hall f) (bf : Blocks f) (i : Fin n)
    (h : (f i).card ≤ 2) :
    ((f i).card = 1 ∧ copies f (f i) = {i}) ∨
    ((f i).card = 2 ∧ ∃ j, j ≠ i ∧ copies f (f i) = {i,j}) := by
  have hc := balanced hf bf i
  have hi : i ∈ copies f (f i) := mem_copies.mpr rfl
  rcases Nat.eq_or_lt_of_le h with h₂ | h₁
  · right
    refine ⟨h₂,?_⟩
    obtain ⟨j,hj,hne⟩ := exists_mem_ne (s := copies f (f i)) (by omega) i
    refine ⟨j,hne,?_⟩
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact insert_subset hi (singleton_subset_iff.mpr hj)
    · simpa [hne.symm] using hc.le.trans h₂.le
  · have hp := card_pos.mpr (row_nonempty hf i)
    left
    refine ⟨by omega,?_⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by rw [card_singleton]; omega)).symm

/-- An edit is specified only by the rows it is allowed to touch. -/
def Edit (S : Finset (Fin n)) (f g : Rows n) : Prop :=
  ∀ i, i ∉ S → f i = g i

def inside (S : Finset (Fin n)) (f : Rows n) (T : Finset (Fin n)) :=
  (copies f T).filter (· ∈ S)

variable {S : Finset (Fin n)}

theorem mem_inside {i : Fin n} {T : Finset (Fin n)} :
    i ∈ inside S f T ↔ f i = T ∧ i ∈ S := by
  simp [inside, mem_copies]

/-- Each block with at least one untouched representative occurs
equally often in the edited rows before and after the edit. -/
theorem anchored_count (hf : Hall f) (bf : Blocks f)
    (hg : Hall g) (bg : Blocks g) (e : Edit S f g) (i : Fin n) (hi : i ∉ S) :
    (inside S f (f i)).card = (inside S g (f i)).card := by
  have total : (copies f (f i)).card = (copies g (f i)).card := by
    rw [balanced hf bf i, e i hi, balanced hg bg i]
  have out : (copies f (f i)).filter (fun k => k ∉ S) =
      (copies g (f i)).filter (fun k => k ∉ S) := by
    ext k
    simp only [mem_filter, mem_copies]
    exact ⟨fun h => ⟨(e k h.2).symm.trans h.1,h.2⟩,
      fun h => ⟨(e k h.2).trans h.1,h.2⟩⟩
  have pf := card_filter_add_card_filter_not (s := copies f (f i)) (· ∈ S)
  have pg := card_filter_add_card_filter_not (s := copies g (f i)) (· ∈ S)
  unfold inside
  rw [out,total] at pf
  exact Nat.add_right_cancel (pf.trans pg.symm)

theorem keep_copy (hf : Hall f) (bf : Blocks f)
    (hg : Hall g) (bg : Blocks g) (e : Edit S f g)
    {i k : Fin n} (hi : i ∉ S) (hk : k ∈ S) (hki : f k = f i) :
    ∃ j ∈ S, g j = f k := by
  have pos := card_pos.mpr (show (inside S f (f i)).Nonempty from
    ⟨k,mem_inside.mpr ⟨hki,hk⟩⟩)
  rw [anchored_count hf bf hg bg e i hi] at pos
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨hj',hjS⟩ := mem_inside.mp hj
  exact ⟨j,hjS,hj'.trans hki.symm⟩

theorem union_subset (hf : Hall f) (bf : Blocks f)
    (hg : Hall g) (bg : Blocks g) (e : Edit S f g) :
    S.biUnion f ⊆ S.biUnion g := by
  intro x hx
  obtain ⟨k,hk,hxk⟩ := mem_biUnion.mp hx
  obtain ⟨i,hxi⟩ := all_inputs hg x
  by_cases hi : i ∈ S
  · exact mem_biUnion.mpr ⟨i,hi,hxi⟩
  · rw [← e i hi] at hxi
    obtain ⟨j,hj,hjk⟩ := keep_copy hf bf hg bg e hi hk (bf k i x hxk hxi)
    exact mem_biUnion.mpr ⟨j,hj,by rwa [hjk]⟩

/-- Preservation of the touched union follows from untouched rows,
without a separate dynamical assumption. -/
theorem preserve_union (hf : Hall f) (bf : Blocks f)
    (hg : Hall g) (bg : Blocks g) (e : Edit S f g) :
    S.biUnion f = S.biUnion g :=
  Subset.antisymm (union_subset hf bf hg bg e)
    (union_subset hg bg hf bf (fun k hk => (e k hk).symm))


/-- Two disjoint rows, one of them already recovered, are determined
by their union and the equal-or-disjoint property after the edit. -/
theorem other_row (hf : Hall f) (bf : Blocks f) (bg : Blocks g)
    {a b c d : Fin n} (diff : f a ≠ f b) (first : g c = f a)
    (un : f a ∪ f b = g c ∪ g d) : g d = f b := by
  have right : f b ⊆ g d := by
    intro x hx
    have h : x ∈ g c ∪ g d := un ▸ mem_union.mpr (Or.inr hx : x ∈ f a ∨ x ∈ f b)
    exact (mem_union.mp h).resolve_left (fun h' => diff (bf a b x (first ▸ h') hx))
  have diff' : g c ≠ g d := by
    obtain ⟨x,hx⟩ := row_nonempty hf b
    intro h
    exact diff (bf a b x (by rw [← first,h]; exact right hx) hx)
  apply Subset.antisymm _ right
  intro x hx
  have h : x ∈ f a ∪ f b := by rw [un]; exact mem_union.mpr (Or.inr hx)
  exact (mem_union.mp h).resolve_left (fun h' =>
    diff' (bg c d x (by rwa [first]) hx))

/-- A two-row edit across different blocks cannot change the unordered
pair of supports if the first support contains at least two inputs.
There is no upper bound on the size of either block. -/
theorem two_edit_left (hf : Hall f) (bf : Blocks f)
    (hg : Hall g) (bg : Blocks g) {a b : Fin n} (e : Edit {a,b} f g)
    (diff : f a ≠ f b) (large : 1 < (f a).card) :
    (g a = f a ∧ g b = f b) ∨ (g a = f b ∧ g b = f a) := by
  rw [← balanced hf bf a] at large
  obtain ⟨i,hi,hne⟩ := exists_mem_ne large a
  have hia := mem_copies.mp hi
  have hib : i ≠ b := fun h => diff (hia.symm.trans (congrArg f h))
  have out : i ∉ ({a,b} : Finset (Fin n)) := by simp [hne,hib]
  obtain ⟨j,hj,hja⟩ := keep_copy hf bf hg bg e out
    (mem_insert_self a {b}) hia.symm
  have un : f a ∪ f b = g a ∪ g b := by
    simpa using preserve_union hf bf hg bg e
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact Or.inl ⟨hja,other_row hf bf bg diff hja un⟩
  · rw [union_comm (g a)] at un
    exact Or.inr ⟨other_row hf bf bg diff hja un,hja⟩

theorem two_edit (hf : Hall f) (bf : Blocks f)
    (hg : Hall g) (bg : Blocks g) {a b : Fin n} (e : Edit {a,b} f g)
    (diff : f a ≠ f b) (large : 1 < (f a).card ∨ 1 < (f b).card) :
    (g a = f a ∧ g b = f b) ∨ (g a = f b ∧ g b = f a) := by
  rcases large with h|h
  · exact two_edit_left hf bf hg bg e diff h
  · have e' : Edit {b,a} f g := by rwa [pair_comm]
    rcases two_edit_left hf bf hg bg e' diff.symm h with h'|h'
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm


/-- If a new support meets an old block and differs from it, every
representative of that old block must have been touched. -/
theorem must_touch (bg : Blocks g) (e : Edit S f g)
    {i j x : Fin n} (hx : x ∈ f i) (hy : x ∈ g j)
    (changed : f i ≠ g j) : copies f (f i) ⊆ S := by
  intro k hk
  by_contra hout
  have old : g k = f i := (e k hout).symm.trans (mem_copies.mp hk)
  exact changed (old.symm.trans (bg k j x (by rwa [old]) hy))

/-- The first row whose support bridges two old blocks requires
touching the combined cardinality of those blocks, even when only
one input from each appears in the bridge. -/
theorem bridge_cost (hf : Hall f) (bf : Blocks f)
    (bg : Blocks g) (e : Edit S f g)
    {a b j x y : Fin n} (diff : f a ≠ f b)
    (hax : x ∈ f a) (hbx : y ∈ f b) (hjx : x ∈ g j) (hjy : y ∈ g j) :
    (f a).card + (f b).card ≤ S.card := by
  have ha : f a ≠ g j := fun h => diff (bf a b y (by rwa [h]) hbx)
  have hb : f b ≠ g j := fun h => diff (bf a b x hax (by rwa [h]))
  have sub := union_subset_iff.mpr
    ⟨must_touch bg e hax hjx ha, must_touch bg e hbx hjy hb⟩
  have dis : Disjoint (copies f (f a)) (copies f (f b)) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      diff ((mem_copies.mp h₁).symm.trans (mem_copies.mp h₂))
  have h := card_le_card sub
  rwa [card_union_of_disjoint dis, balanced hf bf a, balanced hf bf b] at h


/-- Input permutations preserve row sizes, Hall and blocks. -/
def relabel (p : Equiv.Perm (Fin n)) (f : Rows n) : Rows n :=
  fun i => (f i).image p

theorem relabel_hall (hf : Hall f) (p : Equiv.Perm (Fin n)) :
    Hall (relabel p f) := by
  intro S
  unfold relabel
  rw [← biUnion_image, card_image_of_injective _ p.injective]
  exact hf S

theorem relabel_blocks (bf : Blocks f) (p : Equiv.Perm (Fin n)) :
    Blocks (relabel p f) := by
  intro i j x hx hy
  obtain ⟨u,hu,hux⟩ := mem_image.mp hx
  obtain ⟨v,hv,hvx⟩ := mem_image.mp hy
  have uv := p.injective (hux.trans hvx.symm)
  unfold relabel
  rw [bf i j u hu (by rwa [uv])]

/-- The bound in bridge_cost is attained, preserving every row size,
whenever at least one block has two or more input factors. -/
theorem bridge_sharp (hf : Hall f) (bf : Blocks f) {a b : Fin n}
    (diff : f a ≠ f b) (large : 1 < (f a).card) :
    ∃ (S : Finset (Fin n)) (g : Rows n),
      S.card = (f a).card + (f b).card ∧ Hall g ∧ Blocks g ∧ Edit S f g ∧
      (∀ i, (g i).card = (f i).card) ∧
      ∃ x ∈ f a, ∃ y ∈ f b, x ∈ g a ∧ y ∈ g a := by
  obtain ⟨u,hu⟩ := row_nonempty hf a
  obtain ⟨x,hx,hxu⟩ := exists_mem_ne large u
  obtain ⟨y,hy⟩ := row_nonempty hf b
  have hxy : x ≠ y := fun h => diff (bf a b x hx (by rwa [h]))
  let p := Equiv.swap u y
  have dis : Disjoint (copies f (f a)) (copies f (f b)) :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      diff ((mem_copies.mp h₁).symm.trans (mem_copies.mp h₂))
  refine ⟨copies f (f a) ∪ copies f (f b), relabel p f, ?_,
    relabel_hall hf p, relabel_blocks bf p, ?_, ?_, x,hx,y,hy,?_,?_⟩
  · rw [card_union_of_disjoint dis, balanced hf bf a, balanced hf bf b]
  · intro i hi
    unfold relabel
    symm
    apply Eq.trans _ (image_id (s := f i))
    apply image_congr
    intro z hz
    have hzu : z ≠ u := fun h => hi (mem_union.mpr
      (Or.inl (mem_copies.mpr (bf i a z hz (by rwa [h])))))
    have hzy : z ≠ y := fun h => hi (mem_union.mpr
      (Or.inr (mem_copies.mpr (bf i b z hz (by rwa [h])))))
    exact Equiv.swap_apply_of_ne_of_ne hzu hzy
  · intro i
    exact card_image_of_injective _ p.injective
  · exact mem_image.mpr ⟨x,hx,Equiv.swap_apply_of_ne_of_ne hxu hxy⟩
  · exact mem_image.mpr ⟨u,hu,Equiv.swap_apply_left u y⟩

end SupportBlocks

#print axioms SupportBlocks.mem_hits
#print axioms SupportBlocks.mem_copies
#print axioms SupportBlocks.dual_hall
#print axioms SupportBlocks.row_nonempty
#print axioms SupportBlocks.all_inputs
#print axioms SupportBlocks.copies_upper
#print axioms SupportBlocks.balanced
#print axioms SupportBlocks.twins
#print axioms SupportBlocks.mem_inside
#print axioms SupportBlocks.anchored_count
#print axioms SupportBlocks.keep_copy
#print axioms SupportBlocks.union_subset
#print axioms SupportBlocks.preserve_union
#print axioms SupportBlocks.other_row
#print axioms SupportBlocks.two_edit_left
#print axioms SupportBlocks.two_edit
#print axioms SupportBlocks.must_touch
#print axioms SupportBlocks.bridge_cost
#print axioms SupportBlocks.relabel_hall
#print axioms SupportBlocks.relabel_blocks
#print axioms SupportBlocks.bridge_sharp
