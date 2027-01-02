module

public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

/-!
# Honeycomb D26. The graph of directions at one vertex

A finite nonempty simple graph on at most six vertices, without isolates
and with exactly two common neighbors per adjacent pair, is a tetrahedron
or an octahedron. The hypotheses concern the link alone.
-/

open Finset SimpleGraph

namespace DirectionLink

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- No isolated directions. -/
def Active : Prop := ∀ x, ∃ y, G.Adj x y

/-- Underlying adjacency of the tetrahedron. -/
def Tetrahedron : Prop :=
  Fintype.card V = 4 ∧ ∀ x y, G.Adj x y ↔ y ≠ x

/-- Complete graph on six vertices minus the three opposite pairs. -/
def Octahedron : Prop :=
  Fintype.card V = 6 ∧ ∃ opp : V → V,
    Function.Involutive opp ∧ (∀ x, opp x ≠ x) ∧
    ∀ x y, G.Adj x y ↔ y ≠ x ∧ y ≠ opp x

variable [DecidableEq V] [DecidableRel G.Adj]

/-- On every actual edge there are exactly two common neighbors. -/
def Two : Prop := ∀ x y, G.Adj x y →
  (G.neighborFinset x ∩ G.neighborFinset y).card = 2

local notation "N" => G.neighborFinset

theorem degree_lower (ha : Active G) (ht : Two G) (x : V) :
    3 ≤ (N x).card := by
  obtain ⟨y, hxy⟩ := ha x
  have hsub : insert y (N x ∩ N y) ⊆ N x := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact (G.mem_neighborFinset _ _).mpr hxy
    exact (mem_inter.mp hz).1
  have hy : y ∉ N x ∩ N y := fun h => G.notMem_neighborFinset_self _ (mem_inter.mp h).2
  have h := card_le_card hsub
  rwa [card_insert_of_notMem hy, ht _ _ hxy] at h

/-- Two nonadjacent vertices each require three places among at most four others. -/
theorem nonedge_overlap (ha : Active G) (ht : Two G) (hn : Fintype.card V ≤ 6)
    {x y : V} (hxy : x ≠ y) (h : ¬G.Adj x y) :
    1 < (N x ∩ N y).card := by
  have h₁ : x ∉ N x ∪ N y := by
    intro hh
    rcases mem_union.mp hh with hx | hy
    · exact G.notMem_neighborFinset_self _ hx
    exact h ((G.mem_neighborFinset _ _).mp hy).symm
  have h₂ : y ∉ insert x (N x ∪ N y) := by
    intro hh
    rcases mem_insert.mp hh with hyx | hh
    · exact hxy hyx.symm
    rcases mem_union.mp hh with hx | hy
    · exact h ((G.mem_neighborFinset _ _).mp hx)
    exact G.notMem_neighborFinset_self _ hy
  have ub := card_le_univ (insert y (insert x (N x ∪ N y)))
  rw [card_insert_of_notMem h₂, card_insert_of_notMem h₁] at ub
  have hu := card_union_add_card_inter (N x) (N y)
  have hx := degree_lower G ha ht x
  have hy := degree_lower G ha ht y
  omega

/-- At a degree-three vertex all three neighbors are pairwise adjacent. -/
theorem triangle (ht : Two G) {x a b : V} (hx : (N x).card = 3)
    (ha : a ∈ N x) (hb : b ∈ N x) (hab : a ≠ b) : G.Adj a b := by
  have hsub : N x ∩ N a ⊆ (N x).erase a := by
    intro z hz
    obtain ⟨hzx, hza⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hza).ne.symm, hzx⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_erase_of_mem ha, hx, ht _ _ ((G.mem_neighborFinset _ _).mp ha)])
  have hmem : b ∈ N x ∩ N a := by
    rw [heq]
    exact mem_erase.mpr ⟨hab.symm, hb⟩
  exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hmem).2

/-- An exterior vertex would give an edge of that triangle a third common neighbor. -/
theorem degree_three (ha : Active G) (ht : Two G) (hn : Fintype.card V ≤ 6)
    {x : V} (hx : (N x).card = 3) : Tetrahedron G := by
  have universal : ∀ y, y ≠ x → G.Adj x y := by
    intro y hyx
    by_contra h
    obtain ⟨a, b, ha', hb', hab⟩ := one_lt_card_iff.mp
      (nonedge_overlap G ha ht hn hyx.symm h)
    obtain ⟨hxa, hya⟩ := mem_inter.mp ha'
    obtain ⟨hxb, hyb⟩ := mem_inter.mp hb'
    have edge := triangle G ht hx hxa hxb hab
    obtain ⟨c, hxc, hc⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({a,b} : Finset V)) (t := N x) (by simp [hx, hab])
    have hca : c ≠ a := fun he => hc (mem_insert.mpr (Or.inl he))
    have hcb : c ≠ b := fun he => hc (mem_insert.mpr (Or.inr (mem_singleton.mpr he)))
    have hxc' := (G.mem_neighborFinset _ _).mp hxc
    have hyc : y ≠ c := fun he => h (he.symm ▸ hxc')
    have hsub : ({x,y,c} : Finset V) ⊆ N a ∩ N b := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rw [mem_inter, G.mem_neighborFinset, G.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact ⟨((G.mem_neighborFinset _ _).mp hxa).symm,
          ((G.mem_neighborFinset _ _).mp hxb).symm⟩
      · exact ⟨((G.mem_neighborFinset _ _).mp hya).symm,
          ((G.mem_neighborFinset _ _).mp hyb).symm⟩
      exact ⟨triangle G ht hx hxa hxc hca.symm, triangle G ht hx hxb hxc hcb.symm⟩
    have bad := card_le_card hsub
    rw [ht _ _ edge] at bad
    simp [hyx.symm, hxc'.ne, hyc] at bad
  have hu : insert x (N x) = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases e : y = x
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr ((G.mem_neighborFinset _ _).mpr (universal y e)))
  constructor
  · rw [← card_univ, ← hu, card_insert_of_notMem (G.notMem_neighborFinset_self _), hx]
  intro a b
  refine ⟨fun h => h.ne.symm, fun h => ?_⟩
  by_cases hax : a = x
  · subst a
    exact universal _ h
  by_cases hbx : b = x
  · subst b
    exact (universal _ hax).symm
  exact triangle G ht hx ((G.mem_neighborFinset _ _).mpr (universal _ hax))
    ((G.mem_neighborFinset _ _).mpr (universal _ hbx)) h.symm

/-- Every endpoint has degree at least four. Along edges the sum of
degrees is at most the graph order plus two. Hence all degrees equal four. -/
theorem four_regular (ha : Active G) (ht : Two G) (hn : Fintype.card V ≤ 6)
    (h : ∀ x, 4 ≤ (N x).card) (x : V) :
    Fintype.card V = 6 ∧ (N x).card = 4 := by
  obtain ⟨y, hxy⟩ := ha x
  have hh := card_union_add_card_inter (N x) (N y)
  rw [ht x y hxy] at hh
  have h₁ := card_le_univ (N x ∪ N y)
  have h₂ := h x
  have h₃ := h y
  omega

/-- The unique missing vertex other than the vertex itself is its opposite. -/
theorem oct_of_regular (hn : Fintype.card V = 6)
    (h : ∀ x, (N x).card = 4) : Octahedron G := by
  have missing (x : V) : ∃ w, ∀ y, y ≠ x ∧ ¬G.Adj x y ↔ y = w := by
    have hc : ((N x)ᶜ.erase x).card = 1 := by
      rw [card_erase_of_mem (mem_compl.mpr (G.notMem_neighborFinset_self _)),
        card_compl, hn, h]
    obtain ⟨w, hw⟩ := card_eq_one.mp hc
    refine ⟨w, fun y => ?_⟩
    rw [← mem_singleton, ← hw, mem_erase, mem_compl, G.mem_neighborFinset]
  let o : V → V := fun x => Classical.choose (missing x)
  have spec (x y : V) : y ≠ x ∧ ¬G.Adj x y ↔ y = o x :=
    Classical.choose_spec (missing x) y
  have hop (x : V) := (spec x (o x)).mpr rfl
  refine ⟨hn, o, ?_, fun x => (hop x).1, ?_⟩
  · intro x
    exact ((spec (o x) x).mp ⟨(hop x).1.symm, fun h' => (hop x).2 h'.symm⟩).symm
  intro x y
  constructor
  · intro hxy
    exact ⟨hxy.ne.symm, fun hy => ((spec x y).mpr hy).2 hxy⟩
  intro hy
  by_contra hxy
  exact hy.2 ((spec x y).mp ⟨hy.1, hxy⟩)

/-- The small link classification. No connectedness or vertex symmetry needed. -/
theorem classify [Nonempty V] (hn : Fintype.card V ≤ 6)
    (ha : Active G) (ht : Two G) : Tetrahedron G ∨ Octahedron G := by
  by_cases h : ∃ x, (N x).card = 3
  · obtain ⟨x, hx⟩ := h
    exact Or.inl (degree_three G ha ht hn hx)
  have hall (x : V) : 4 ≤ (N x).card := by
    have hlo := degree_lower G ha ht x
    have hne : (N x).card ≠ 3 := fun hx => h ⟨x, hx⟩
    omega
  have reg := four_regular G ha ht hn hall
  obtain ⟨x⟩ := ‹Nonempty V›
  exact Or.inr (oct_of_regular G (reg x).1 (fun v => (reg v).2))

theorem six_arm (hn : Fintype.card V = 6) (ha : Active G) (ht : Two G) :
    Octahedron G := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases classify G hn.le ha ht with h | h
  · have := h.1
    omega
  exact h

/-- The two shapes actually meet the local condition. -/
theorem tetrahedron_valid (h : Tetrahedron G) : Active G ∧ Two G := by
  obtain ⟨hn, edge⟩ := h
  have row (x : V) : N x = univ.erase x := by
    ext z
    simp [G.mem_neighborFinset, edge]
  constructor
  · intro x
    have hc : (N x).card = 3 := by
      rw [row, card_erase_of_mem (mem_univ _), card_univ, hn]
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (N x).card by omega)
    exact ⟨y, (G.mem_neighborFinset _ _).mp hy⟩
  intro x y hxy
  have e : N x ∩ N y = (N x).erase y := by
    ext z
    simp [row, and_comm]
  rw [e, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxy), row,
      card_erase_of_mem (mem_univ _), card_univ, hn]

theorem octahedron_valid (h : Octahedron G) : Active G ∧ Two G := by
  obtain ⟨hn, o, inv, der, edge⟩ := h
  have hc (x : V) : (N x).card = 4 := by
    have row : N x = (univ.erase x).erase (o x) := by
      ext z
      simp [G.mem_neighborFinset, edge, and_comm]
    rw [row, card_erase_of_mem (mem_erase.mpr ⟨der x, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, hn]
  constructor
  · intro x
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (N x).card by rw [hc]; omega)
    exact ⟨y, (G.mem_neighborFinset _ _).mp hy⟩
  intro x y hxy
  have eq : N x ∩ N y = ((N x).erase y).erase (o y) := by
    ext z
    rw [mem_inter, mem_erase, mem_erase, G.mem_neighborFinset y, edge]
    exact ⟨fun ⟨a,b,c⟩ => ⟨c,b,a⟩, fun ⟨a,b,c⟩ => ⟨c,b,a⟩⟩
  have hy : y ∈ N x := (G.mem_neighborFinset _ _).mpr hxy
  have hoy : o y ∈ (N x).erase y := by
    rw [mem_erase, G.mem_neighborFinset, edge]
    exact ⟨der y, ((edge y x).mp hxy.symm).2.symm, fun e => hxy.ne (inv.injective e).symm⟩
  rw [eq, card_erase_of_mem hoy, card_erase_of_mem hy, hc]

theorem classify_iff [Nonempty V] (hn : Fintype.card V ≤ 6) :
    Active G ∧ Two G ↔ Tetrahedron G ∨ Octahedron G := by
  refine ⟨fun h => classify G hn h.1 h.2, ?_⟩
  rintro (h | h)
  · exact tetrahedron_valid G h
  exact octahedron_valid G h


/-- An observed pair of distinct arms without a square rules out the tetrahedron. -/
theorem missing_forces_six (hn : Fintype.card V ≤ 6) (ha : Active G) (ht : Two G)
    {x y : V} (hxy : x ≠ y) (hm : ¬G.Adj x y) : Octahedron G := by
  have : Nonempty V := ⟨x⟩
  rcases classify G hn ha ht with h | h
  · exact False.elim (hm ((h.2 x y).mpr hxy.symm))
  exact h

/-- Two tetrahedra meeting only in vertex zero. -/
def seven : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x.val ≤ 3 ↔ y.val ≤ 3))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    exact .inr (.inr h.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance sevenDec : DecidableRel seven.Adj := by
  intro x y
  change Decidable (x ≠ y ∧ (x = 0 ∨ y = 0 ∨ (x.val ≤ 3 ↔ y.val ≤ 3)))
  infer_instance

/-- The numerical cap is sharp for the local theorem. The common vertex
is adjacent to all other vertices, so connectedness would not suffice. -/
theorem seven_counterexample :
    Active seven ∧ Two seven ∧ (∀ x, x ≠ 0 → seven.Adj 0 x) ∧
    ¬(Tetrahedron seven ∨ Octahedron seven) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Active
    decide
  · unfold Two
    simp only [SimpleGraph.neighborFinset_eq_filter]
    decide
  · decide
  rintro (h | h)
  · have hh := h.1
    simp at hh
  have hh := h.1
  simp at hh


/-- Two nonadjacent poles joined to a five-cycle. -/
def bipolar : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧
    ((x.val < 2 ∧ 2 ≤ y.val) ∨ (y.val < 2 ∧ 2 ≤ x.val) ∨
      (2 ≤ x.val ∧ 2 ≤ y.val ∧
        (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
         x.val + 4 = y.val ∨ y.val + 4 = x.val)))
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | h | ⟨h₁, h₂, h⟩
    · exact .inr (.inl h)
    · exact .inl h
    exact .inr (.inr ⟨h₂, h₁, by omega⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance bipolarDec : DecidableRel bipolar.Adj := by
  intro x y
  unfold bipolar
  dsimp
  infer_instance

/-- A second seven-arm example. Every vertex has degree four or five,
so each direction participates and each also has a missing partner. -/
theorem bipyramid_counterexample :
    Active bipolar ∧ Two bipolar ∧
    (∀ x, ∃ y, x ≠ y ∧ ¬bipolar.Adj x y) ∧
    (∀ x, (bipolar.neighborFinset x).card = if x.val < 2 then 5 else 4) ∧
    ¬(Tetrahedron bipolar ∨ Octahedron bipolar) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Active
    decide
  · unfold Two
    simp only [SimpleGraph.neighborFinset_eq_filter]
    decide
  · decide
  · simp only [SimpleGraph.neighborFinset_eq_filter]
    decide
  rintro (h | h)
  · have hh := h.1
    simp at hh
  have hh := h.1
  simp at hh


end DirectionLink

namespace DirectionLink
section Colored
variable {V : Type*} {G : SimpleGraph V}

variable {X : Type*}

/-- Each colour flips its own bit and is physically reversible. Distinct
colours commute at a point exactly for prescribed edges of the link. -/
structure Frame (L : SimpleGraph V) (X : Type*) where
  step : V → X → X
  bit : X → V → Bool
  twice : ∀ i, Function.Involutive (step i)
  own : ∀ i x, bit (step i x) i = !(bit x i)
  other : ∀ i j x, i ≠ j → bit (step i x) j = bit x j
  commute : ∀ i j x, i ≠ j →
    (step j (step i x) = step i (step j x) ↔ L.Adj i j)

variable (F : Frame G X)

/-- Different colours give different neighbors. -/
theorem Frame.separate (x : X) : Function.Injective (fun i => F.step i x) := by
  intro i j e
  by_contra hij
  have eq := congrArg (fun z => F.bit z i) e
  change F.bit (F.step i x) i = F.bit (F.step j x) i at eq
  rw [F.own, F.other _ _ _ (Ne.symm hij)] at eq
  cases F.bit x i <;> simp_all

/-- A genuine square from the two distinct arms has a common far corner. -/
def Closes (x : X) (i j : V) (w : X) : Prop :=
  w ≠ x ∧ ∃ r s, F.step r (F.step i x) = w ∧ F.step s (F.step j x) = w

theorem close_iff {i j : V} (hij : i ≠ j) (x w : X) :
    Closes F x i j w ↔ G.Adj i j ∧ w = F.step j (F.step i x) := by
  constructor
  · rintro ⟨hne, r, s, hr, hs⟩
    have hri : r ≠ i := by
      rintro rfl
      exact hne (hr.symm.trans (F.twice _ _))
    have hsj : s ≠ j := by
      rintro rfl
      exact hne (hs.symm.trans (F.twice _ _))
    have h₁ : s = i := by
      by_contra hsi
      have e : F.bit (F.step r (F.step i x)) i = F.bit (F.step s (F.step j x)) i :=
        congrArg (fun z => F.bit z i) (hr.trans hs.symm)
      rw [F.other _ _ _ hri, F.own, F.other _ _ _ hsi, F.other _ _ _ hij.symm] at e
      cases F.bit x i <;> simp_all
    have h₂ : r = j := by
      by_contra hrj
      have e : F.bit (F.step s (F.step j x)) j = F.bit (F.step r (F.step i x)) j :=
        congrArg (fun z => F.bit z j) (hs.trans hr.symm)
      rw [F.other _ _ _ hsj, F.own, F.other _ _ _ hrj, F.other _ _ _ hij] at e
      cases F.bit x j <;> simp_all
    subst s r
    exact ⟨(F.commute _ _ _ hij).mp (hr.trans hs.symm), hr.symm⟩
  rintro ⟨h, rfl⟩
  refine ⟨?_, j, i, rfl, ((F.commute _ _ _ hij).mpr h).symm⟩
  intro e
  have eq := congrArg (F.step j) e
  rw [F.twice j _] at eq
  exact hij (F.separate x eq)

/-- From the corner b unused by the chosen route, x and z are its i and j
neighbors. Off-arm labels u and v at x and z respectively share a witness w. -/
def Shared (b : X) (i j u v : V) : Prop :=
  ∃ w, Closes F (F.step i b) i u w ∧ Closes F (F.step j b) j v w

theorem shared_iff {i j u v : V} (hi : i ≠ u) (hj : j ≠ v) (b : X) :
    Shared F b i j u v ↔ u = v ∧ G.Adj i u ∧ G.Adj j u := by
  simp only [Shared, close_iff F hi, close_iff F hj, F.twice i _, F.twice j _]
  constructor
  · rintro ⟨w, ⟨hu, h₁⟩, ⟨hv, h₂⟩⟩
    have e := F.separate b (h₁.symm.trans h₂)
    subst v
    exact ⟨rfl, hu, hv⟩
  rintro ⟨rfl, hu, hv⟩
  exact ⟨F.step u b, ⟨hu, rfl⟩, ⟨hv, rfl⟩⟩

end Colored


section Realization
variable {V R : Type*} [DecidableEq V] [AddCommGroup R] (G : SimpleGraph V)

/-- We allow ordered pairs including repeated entries, so no order on the
colours is needed. One orientation per proper nonedge suffices in the text. -/
abbrev Nonedge := {p : V × V // ¬G.Adj p.1 p.2}

abbrev Board (R : Type*) := (V → Bool) × (Nonedge G → R)

variable (d : R)

def turn (i : V) (e : Nonedge G) (r : R) : R :=
  if i = e.val.1 then -r else if i = e.val.2 then d - r else r

def hop (i : V) (x : Board G R) : Board G R :=
  (fun j => if i = j then !(x.1 j) else x.1 j, fun e => turn G d i e (x.2 e))

theorem turn_twice (i : V) (e : Nonedge G) (r : R) :
    turn G d i e (turn G d i e r) = r := by
  unfold turn
  split
  · simp
  split <;> simp

theorem turn_adj {i j : V} (h : G.Adj i j) (e : Nonedge G) (r : R) :
    turn G d j e (turn G d i e r) = turn G d i e (turn G d j e r) := by
  by_cases hi : i = e.val.1
  · have hj₁ : j ≠ e.val.1 := fun he => h.ne (hi.trans he.symm)
    have hj₂ : j ≠ e.val.2 := by
      intro he
      rw [hi, he] at h
      exact e.property h
    simp [turn, hj₁, hj₂]
  by_cases hi' : i = e.val.2
  · have hj₂ : j ≠ e.val.2 := fun he => h.ne (hi'.trans he.symm)
    have hj₁ : j ≠ e.val.1 := by
      intro he
      rw [hi', he] at h
      exact e.property h.symm
    simp [turn, hj₁, hj₂]
  simp [turn, hi, hi']

theorem hop_adj {i j : V} (h : G.Adj i j) (x : Board G R) :
    hop G d j (hop G d i x) = hop G d i (hop G d j x) := by
  apply Prod.ext
  · funext k
    by_cases hi : i = k
    · subst k
      simp [hop, h.ne.symm]
    simp [hop, hi]
  funext e
  exact turn_adj G d h e _

theorem hop_nonadj {i j : V} (h : ¬G.Adj i j) (hne : i ≠ j)
    (hd : d ≠ -d) (x : Board G R) :
    hop G d j (hop G d i x) ≠ hop G d i (hop G d j x) := by
  intro e
  let p : Nonedge G := ⟨(i,j), h⟩
  have hh := congrArg (fun z : Board G R => z.2 p) e
  change turn G d j p (turn G d i p (x.2 p)) =
    turn G d i p (turn G d j p (x.2 p)) at hh
  have hi : p.val.1 = i := rfl
  have hj : p.val.2 = j := rfl
  simp [turn, hi, hj, hne.symm] at hh
  rw [sub_eq_add_neg] at hh
  exact hd (add_right_cancel (hh.trans (add_comm _ _)))

/-- Every prescribed simple graph is the square link of an involutive
colour system. One can restrict to a connected component. -/
def realize (hd : d ≠ -d) : Frame G (Board G R) where
  step := hop G d
  bit x := x.1
  twice i x := by
    apply Prod.ext
    · funext k
      by_cases h : i = k <;> simp [hop, h]
    funext e
    exact turn_twice G d i e _
  own i x := by simp [hop]
  other i j x h := by simp [hop, h]
  commute i j x h := by
    refine ⟨fun e => ?_, fun h' => hop_adj G d h' x⟩
    by_contra hn
    exact hop_nonadj G d hn h hd x e

end Realization

section Response
variable {V X : Type*} {G : SimpleGraph V} (F : Frame G X)

/-- Geometric off-arm support. The endpoint labels must avoid both square arms. -/
def OffArm (b : X) (i j u v : V) : Prop :=
  i ≠ u ∧ j ≠ u ∧ i ≠ v ∧ j ≠ v ∧ Shared F b i j u v

theorem off_iff (b : X) (i j u v : V) :
    OffArm F b i j u v ↔ u = v ∧ G.Adj i u ∧ G.Adj j u := by
  constructor
  · rintro ⟨hi, _, _, hj, h⟩
    exact (shared_iff F hi hj b).mp h
  rintro ⟨rfl, hi, hj⟩
  exact ⟨hi.ne, hj.ne, hi.ne, hj.ne, (shared_iff F hi.ne hj.ne b).mpr ⟨rfl, hi, hj⟩⟩

/-- The same two diagonal entries are obtained for either unused corner. -/
theorem two_responses [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (ht : Two G) {i j : V} (he : G.Adj i j) :
    ∃ a c, a ≠ c ∧ ∀ b u v,
      OffArm F b i j u v ↔ (u = a ∧ v = a) ∨ (u = c ∧ v = c) := by
  obtain ⟨a, c, hne, h⟩ := card_eq_two.mp (ht _ _ he)
  refine ⟨a, c, hne, fun b u v => ?_⟩
  have h' : G.Adj i u ∧ G.Adj j u ↔ u = a ∨ u = c := by
    rw [← G.mem_neighborFinset, ← G.mem_neighborFinset, ← mem_inter, h,
      mem_insert, mem_singleton]
  rw [off_iff, h']
  constructor
  · rintro ⟨rfl, hu | hu⟩
    · exact Or.inl ⟨hu, hu⟩
    exact Or.inr ⟨hu, hu⟩
  rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact ⟨h₁.trans h₂.symm, Or.inl h₁⟩
  exact ⟨h₁.trans h₂.symm, Or.inr h₁⟩

/-- Applied together with the concrete realization, this yields seven-arm
models with the required geometric support on every square. -/
theorem seven_responses {R : Type*} [AddCommGroup R] (d : R) (hd : d ≠ -d)
    {i j : Fin 7} (he : bipolar.Adj i j) :
    ∃ a c, a ≠ c ∧ ∀ b u v,
      OffArm (realize bipolar d hd) b i j u v ↔ (u = a ∧ v = a) ∨ (u = c ∧ v = c) :=
  two_responses (realize bipolar d hd) bipyramid_counterexample.2.1 he

end Response

section Walk
variable {V R : Type*} [DecidableEq V] [AddCommGroup R] (G : SimpleGraph V) (d : R)

/-- The four-step word along two colours, each twice. -/
def four (i j : V) (x : Board G R) : Board G R :=
  hop G d j (hop G d i (hop G d j (hop G d i x)))

theorem four_bits (i j : V) (x : Board G R) : (four G d i j x).1 = x.1 := by
  funext k
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [four, hop, hi, hj]

/-- Noncommuting colour pairs permit a translation by 2d at fixed parity. -/
theorem four_moves {i j : V} (hne : i ≠ j) (h : ¬G.Adj i j) (x : Board G R) :
    let p : Nonedge G := ⟨(i,j), h⟩
    (four G d i j x).2 p = d + d + x.2 p := by
  dsimp
  simp [four, hop, turn, hne.symm, add_assoc, sub_eq_add_neg, add_comm]

theorem four_other (i j : V) (x : Board G R) (p : Nonedge G)
    (h : p.val ≠ (i,j)) (hr : p.val ≠ (j,i)) (hne : i ≠ j) :
    (four G d i j x).2 p = x.2 p := by
  change turn G d j p (turn G d i p (turn G d j p (turn G d i p (x.2 p)))) = x.2 p
  by_cases hi : i = p.val.1 ∨ i = p.val.2
  · have hj₁ : j ≠ p.val.1 := by
      intro hh
      rcases hi with hi | hi
      · exact hne (hi.trans hh.symm)
      exact hr (Prod.ext hh.symm hi.symm)
    have hj₂ : j ≠ p.val.2 := by
      intro hh
      rcases hi with hi | hi
      · exact h (Prod.ext hi.symm hh.symm)
      exact hne (hi.trans hh.symm)
    have hj (r : R) : turn G d j p r = r := by simp [turn, hj₁, hj₂]
    rw [hj, hj, turn_twice]
  have hi' (r : R) : turn G d i p r = r := by
    have hi₁ : i ≠ p.val.1 := fun h => hi (Or.inl h)
    have hi₂ : i ≠ p.val.2 := fun h => hi (Or.inr h)
    simp [turn, hi₁, hi₂]
  rw [hi', hi', turn_twice]

end Walk
end DirectionLink

#print axioms DirectionLink.classify
#print axioms DirectionLink.six_arm
#print axioms DirectionLink.classify_iff
#print axioms DirectionLink.missing_forces_six
#print axioms DirectionLink.seven_counterexample
#print axioms DirectionLink.bipyramid_counterexample
#print axioms DirectionLink.close_iff
#print axioms DirectionLink.shared_iff
#print axioms DirectionLink.realize
#print axioms DirectionLink.two_responses
#print axioms DirectionLink.seven_responses
#print axioms DirectionLink.four_bits
#print axioms DirectionLink.four_moves
#print axioms DirectionLink.four_other
