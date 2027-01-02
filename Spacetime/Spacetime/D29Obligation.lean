module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# D29. How a fixed return restricts admissible plays

L is the graph of links *between arms at one site*. There is no global graph,
upper degree assumption, assigned opposite, or given involution here.
The return hypothesis concerns the full possible values, including absence.
-/

open Finset SimpleGraph

namespace Obligation

variable {V W : Type*} [Fintype V] [DecidableEq V]

def used (f : V → Option W) : Finset V :=
  univ.filter fun x => (f x).isSome = true

variable (L : SimpleGraph V) [DecidableRel L.Adj]
local notation "N" => L.neighborFinset
local notation "q" => Fintype.card V
variable (possible : V → (V → Option W) → Prop)

/-- Each admissible play occupies all but two arms including the inlet.
Coverage concerns the union over plays at the same inlet. -/
structure Rules : Prop where
  live : ∀ a, ∃ f, possible a f
  legal : ∀ a f, possible a f → used f ⊆ N a
  size : ∀ a f, possible a f → (used f).card + 2 = q
  covers : ∀ a c, L.Adj a c → ∃ f, possible a f ∧ c ∈ used f
  returns : ∀ a c, L.Adj a c → (N a ∩ N c).Nonempty →
    ∃ r : Option W → V,
      Set.InjOn r {s | ∃ f, possible a f ∧ f c = s} ∧
      ∀ f, possible a f → r (f c) = c

def Fit : Prop := ∀ a c, L.Adj a c → (N a ∩ N c).card ≤ 2

def Triangle : Prop := ∃ a b c, L.Adj a b ∧ L.Adj a c ∧ L.Adj b c

/-- The six vertices form three opposite pairs. Exactly the other four
vertices are neighbors. Adjacent vertices have two common neighbors. -/
def Octahedral : Prop :=
  q = 6 ∧
  (∀ a, (N a).card = 4) ∧
  (∀ a, ∃! b, b ≠ a ∧ ¬ L.Adj a b) ∧
  ∀ a c, L.Adj a c → (N a ∩ N c).card = 2

theorem pinned (h : Rules L possible) {a c : V} (ac : L.Adj a c)
    (ht : (N a ∩ N c).Nonempty) {f g} (hf : possible a f) (hg : possible a g) :
    f c = g c := by
  obtain ⟨r,hi,hr⟩ := h.returns a c ac ht
  exact hi ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ ((hr f hf).trans (hr g hg).symm)

theorem mandatory (h : Rules L possible) {a c : V} (ac : L.Adj a c)
    (ht : (N a ∩ N c).Nonempty) {f} (hf : possible a f) :
    c ∈ used f := by
  obtain ⟨g,hg,hu⟩ := h.covers a c ac
  exact mem_filter.mpr ⟨mem_univ _, by
    rw [pinned L possible h ac ht hf hg]
    exact (mem_filter.mp hu).2⟩

theorem degree_floor (h : Rules L possible) (a : V) :
    q ≤ (N a).card + 2 := by
  obtain ⟨f,hf⟩ := h.live a
  have hd := card_le_card (h.legal a f hf)
  have hs := h.size a f hf
  omega

theorem common_floor (h : Rules L possible) (a c : V) :
    q ≤ (N a ∩ N c).card + 4 := by
  have ha := degree_floor L possible h a
  have hc := degree_floor L possible h c
  have hu := card_le_univ (N a ∪ N c)
  have hi := card_union_add_card_inter (N a) (N c)
  omega

theorem upper_bound (h : Rules L possible) (b : Fit L) {a c : V}
    (ac : L.Adj a c) : q ≤ 6 := by
  have ht := common_floor L possible h a c
  have hu := b a c ac
  omega

theorem shared (h : Rules L possible) (large : 5 ≤ q) (a c : V) :
    (N a ∩ N c).Nonempty := by
  have ht := common_floor L possible h a c
  exact card_pos.mp (by omega)

theorem all_neighbors (h : Rules L possible) (large : 5 ≤ q)
    {a f} (hf : possible a f) : used f = N a := by
  apply Subset.antisymm (h.legal a f hf)
  intro c hc
  exact mandatory L possible h ((L.mem_neighborFinset _ _).mp hc)
    (shared L possible h large a c) hf

theorem regular (h : Rules L possible) (large : 5 ≤ q) (a : V) :
    (N a).card + 2 = q := by
  obtain ⟨f,hf⟩ := h.live a
  rw [← all_neighbors L possible h large hf]
  exact h.size a f hf

theorem no_five (h : Rules L possible) : q ≠ 5 := by
  intro five
  have eq : ∀ a, L.degree a = 3 := by
    intro a
    have ha := regular L possible h (by omega) a
    rw [L.card_neighborFinset_eq_degree] at ha
    omega
  have parity := L.sum_degrees_eq_twice_card_edges
  simp only [eq, sum_const, card_univ, five, smul_eq_mul] at parity
  omega


theorem triangle_subset (h : Rules L possible) {a b c : V} (ab : L.Adj a b)
    (ac : L.Adj a c) (bc : L.Adj b c) {f} (hf : possible a f) :
    ({b,c} : Finset V) ⊆ used f := by
  have hb : b ∈ used f :=
    mandatory L possible h ab ⟨c, mem_inter.mpr
      ⟨(L.mem_neighborFinset _ _).mpr ac, (L.mem_neighborFinset _ _).mpr bc⟩⟩ hf
  have hc : c ∈ used f :=
    mandatory L possible h ac ⟨b, mem_inter.mpr
      ⟨(L.mem_neighborFinset _ _).mpr ab, (L.mem_neighborFinset _ _).mpr bc.symm⟩⟩ hf
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hb
  · rw [mem_singleton.mp hx]
    exact hc

theorem triangle_floor (h : Rules L possible) (ht : Triangle L) : 4 ≤ q := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := ht
  obtain ⟨f,hf⟩ := h.live a
  have hbc := card_le_card (triangle_subset L possible h ab ac bc hf)
  have hp : ({b,c} : Finset V).card = 2 := by simp [bc.ne]
  have hs := h.size a f hf
  omega

/-- With at most four arms, both required slots exhaust every play at
the inlet. Since each neighbor occurs somewhere, no more are adjacent. -/
theorem saturated (h : Rules L possible) (small : q ≤ 4) {a b c : V}
    (ab : L.Adj a b) (ac : L.Adj a c) (bc : L.Adj b c) :
    N a = {b,c} := by
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨f,hf,hu⟩ := h.covers a x ((L.mem_neighborFinset _ _).mp hx)
    have hp : ({b,c} : Finset V).card = 2 := by simp [bc.ne]
    have hs := h.size a f hf
    have he := eq_of_subset_of_card_le (triangle_subset L possible h ab ac bc hf)
      (by omega)
    exact he.symm ▸ hu
  · intro hx
    obtain ⟨f,hf⟩ := h.live a
    exact h.legal a f hf (triangle_subset L possible h ab ac bc hf hx)

theorem triangle_large (h : Rules L possible) (ht : Triangle L) : 5 ≤ q := by
  by_contra! small
  have floor := triangle_floor L possible h ht
  obtain ⟨a,b,c,ab,ac,bc⟩ := ht
  have na := saturated L possible h (by omega) ab ac bc
  have nb := saturated L possible h (by omega) ab.symm bc ac
  have nc := saturated L possible h (by omega) ac.symm bc.symm ab
  let S : Finset V := {a,b,c}
  have hs : S.card = 3 := card_eq_three.mpr ⟨a,b,c,ab.ne,ac.ne,bc.ne,rfl⟩
  have hd : (univ \ S).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ S),card_univ]
    omega
  obtain ⟨d,hout⟩ := card_eq_one.mp hd
  have hdS : d ∉ S := (mem_sdiff.mp
    (show d ∈ univ \ S from hout.symm ▸ mem_singleton_self d)).2
  simp only [S,mem_insert,mem_singleton,not_or] at hdS
  have hl := degree_floor L possible h d
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (N d).card by omega)
  have dx := (L.mem_neighborFinset _ _).mp hx
  have hdx := (L.mem_neighborFinset _ _).mpr dx.symm
  have hxS : x ∈ S := by
    by_contra hn
    have hxd : x ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,hn⟩
    rw [hout,mem_singleton] at hxd
    exact dx.ne hxd.symm
  simp only [S,mem_insert,mem_singleton] at hxS
  rcases hxS with rfl | rfl | rfl
  · simp [na,hdS.2.1,hdS.2.2] at hdx
  · simp [nb,hdS.1,hdS.2.2] at hdx
  · simp [nc,hdS.1,hdS.2.1] at hdx

theorem six (h : Rules L possible) (b : Fit L) (ht : Triangle L) : q = 6 := by
  have lo := triangle_large L possible h ht
  have ne := no_five L possible h
  obtain ⟨a,c,_,ac,-⟩ := ht
  have hi := upper_bound L possible h b ac
  omega

theorem opposite (h : Rules L possible) (large : 5 ≤ q) (a : V) :
    ∃! b, b ≠ a ∧ ¬ L.Adj a b := by
  have hs := regular L possible h large a
  have ha : (univ \ insert a (N a)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      card_insert_of_notMem (L.notMem_neighborFinset_self a)]
    omega
  obtain ⟨b,hb⟩ := card_eq_one.mp ha
  have iff (x : V) : x ≠ a ∧ ¬ L.Adj a x ↔ x = b := by
    rw [← mem_singleton,← hb]
    simp [ne_eq]
  exact ⟨b,(iff b).mpr rfl,fun c hc => (iff c).mp hc⟩

theorem octahedron (h : Rules L possible) (b : Fit L) (ht : Triangle L) :
    Octahedral L := by
  have hq := six L possible h b ht
  refine ⟨hq,?_,opposite L possible h (by omega),?_⟩
  · intro a
    have ha := regular L possible h (by omega) a
    omega
  · intro a c ac
    have lo := common_floor L possible h a c
    have hi := b a c ac
    omega

theorem play_unique (h : Rules L possible) (large : 5 ≤ q)
    {a f g} (hf : possible a f) (hg : possible a g) : f = g := by
  funext c
  by_cases ac : L.Adj a c
  · exact pinned L possible h ac (shared L possible h large a c) hf hg
  · have absent (k) (hk : possible a k) : k c = none := by
      cases eq : k c with
      | none => rfl
      | some y =>
        have hc : c ∈ used k := mem_filter.mpr ⟨mem_univ _,by simp [eq]⟩
        exact False.elim (ac ((L.mem_neighborFinset _ _).mp (h.legal a k hk hc)))
    exact (absent f hf).trans (absent g hg).symm


/-- No triangle need be assumed when there are at least five arms. -/
theorem large_triangle (h : Rules L possible) (large : 5 ≤ q) :
    Triangle L := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < q by omega)
  have ha := degree_floor L possible h a
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (N a).card by omega)
  obtain ⟨b,hb⟩ := shared L possible h large a c
  obtain ⟨hab,hcb⟩ := mem_inter.mp hb
  exact ⟨a,c,b,(L.mem_neighborFinset _ _).mp hc,
    (L.mem_neighborFinset _ _).mp hab, (L.mem_neighborFinset _ _).mp hcb⟩

theorem dichotomy (h : Rules L possible) (b : Fit L) :
    (q ≤ 4 ∧ ¬ Triangle L) ∨ Octahedral L := by
  by_cases ht : Triangle L
  · exact Or.inr (octahedron L possible h b ht)
  · refine Or.inl ⟨?_,ht⟩
    by_contra! high
    exact ht (large_triangle L possible h high)

/-- The three opposite pairs are derived, including reciprocity. -/
theorem opposite_involution (h : Rules L possible) (large : 5 ≤ q) :
    ∃ ι : V → V, Function.Involutive ι ∧ (∀ a, ι a ≠ a) ∧
      ∀ a c, L.Adj a c ↔ c ≠ a ∧ c ≠ ι a := by
  classical
  let I (a : V) := Classical.choose (opposite L possible h large a)
  have p (a : V) : I a ≠ a ∧ ¬ L.Adj a (I a) :=
    (Classical.choose_spec (opposite L possible h large a)).1
  have u (a c : V) (hc : c ≠ a ∧ ¬ L.Adj a c) : c = I a :=
    (Classical.choose_spec (opposite L possible h large a)).2 c hc
  refine ⟨I,?_,fun a => (p a).1,?_⟩
  · intro a
    exact (u (I a) a ⟨(p a).1.symm, fun ha => (p a).2 ha.symm⟩).symm
  · intro a c
    constructor
    · intro ac
      exact ⟨ac.ne.symm,fun hc => (p a).2 (hc ▸ ac)⟩
    · intro hc
      by_contra hn
      exact hc.2 (u a c ⟨hc.1,hn⟩)

/-- On the small side, four arms can have exactly two neighbors each.
The statement concerns all rules on four arms, without any Fit premise. -/
theorem four_regular (h : Rules L possible) (four : q = 4) (a : V) :
    (N a).card = 2 := by
  have lo := degree_floor L possible h a
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (N a).card by omega)
  have lc := degree_floor L possible h c
  have he : (N a ∩ N c).card = 0 := by
    by_contra hn
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (N a ∩ N c).card by omega)
    obtain ⟨hab,hcb⟩ := mem_inter.mp hb
    have lg := triangle_large L possible h
      ⟨a,c,b,(L.mem_neighborFinset _ _).mp hc,
        (L.mem_neighborFinset _ _).mp hab, (L.mem_neighborFinset _ _).mp hcb⟩
    omega
  have hu := card_le_univ (N a ∪ N c)
  have hi := card_union_add_card_inter (N a) (N c)
  omega

/-- A local consistency check with a single response value on occupied
slots. The physical derivation of the response map is a separate issue. -/
def canonical (a c : V) : Option Unit := if L.Adj a c then some () else none

omit [DecidableEq V] in
theorem canonical_used (a : V) : used (canonical L a) = N a := by
  ext c
  by_cases ac : L.Adj a c <;> simp [used,canonical,ac]

theorem octahedral_example (ho : Octahedral L) :
    Rules L (fun a f => f = canonical L a) ∧ Fit L := by
  refine ⟨⟨fun a => ⟨canonical L a,rfl⟩,?_,?_,?_,?_⟩,?_⟩
  · intro a f hf
    rw [hf,canonical_used]
  · intro a f hf
    rw [hf,canonical_used,ho.2.1,ho.1]
  · intro a c ac
    refine ⟨canonical L a,rfl,?_⟩
    rw [canonical_used]
    exact (L.mem_neighborFinset _ _).mpr ac
  · intro a c _ _
    refine ⟨fun _ => c,?_,fun _ _ => rfl⟩
    intro x hx y hy _
    obtain ⟨f,hf,rfl⟩ := hx
    obtain ⟨g,hg,rfl⟩ := hy
    rw [hf,hg]
  · intro a c ac
    exact le_of_eq (ho.2.2.2 a c ac)

end Obligation

#print axioms Obligation.pinned
#print axioms Obligation.mandatory
#print axioms Obligation.degree_floor
#print axioms Obligation.common_floor
#print axioms Obligation.upper_bound
#print axioms Obligation.shared
#print axioms Obligation.all_neighbors
#print axioms Obligation.regular
#print axioms Obligation.no_five
#print axioms Obligation.triangle_subset
#print axioms Obligation.triangle_floor
#print axioms Obligation.saturated
#print axioms Obligation.triangle_large
#print axioms Obligation.six
#print axioms Obligation.opposite
#print axioms Obligation.octahedron
#print axioms Obligation.play_unique
#print axioms Obligation.large_triangle
#print axioms Obligation.dichotomy
#print axioms Obligation.opposite_involution
#print axioms Obligation.four_regular
#print axioms Obligation.canonical_used
#print axioms Obligation.octahedral_example
