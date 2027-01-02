module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# D27. Service and the shape of a link

The rational score is an input. For an arbitrary finite simple graph with
at most two common neighbors per edge, it rules out all orders above six.
No regularity, activity, exact response count or upper order bound is assumed.
-/

open Finset SimpleGraph

namespace ServiceLink

def score (q s : ℕ) : ℚ :=
  (↑(q - 1 + 18*s) : ℚ) / (↑(16*(q-1) + 18*s) : ℚ)

theorem half {q : ℕ} (h : 2 ≤ q) (s : ℕ) :
    (1 : ℚ)/2 < score q s ↔ 7*(q-1) < 9*s := by
  have pos : (0 : ℚ) < (↑(16*(q-1)+18*s) : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [score, div_lt_div_iff₀ (by norm_num) pos]
  norm_cast
  omega

theorem wheel_level {q : ℕ} (h : 2 ≤ q) (s : ℕ) :
    (29 : ℚ)/59 < score q s ↔ 3*(q-1) < 4*s := by
  have pos : (0 : ℚ) < (↑(16*(q-1)+18*s) : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [score, div_lt_div_iff₀ (by norm_num) pos]
  norm_cast
  omega

theorem bipolar_level {q : ℕ} (h : 2 ≤ q) (s : ℕ) :
    (13 : ℚ)/28 < score q s ↔ 2*(q-1) < 3*s := by
  have pos : (0 : ℚ) < (↑(16*(q-1)+18*s) : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [score, div_lt_div_iff₀ (by norm_num) pos]
  norm_cast
  omega

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Complete : Prop := ∀ x y, G.Adj x y ↔ y ≠ x

/-- Opposite pairs as in D26. -/
def Octahedron : Prop :=
  Fintype.card V = 6 ∧ ∃ opp : V → V,
    Function.Involutive opp ∧ (∀ x, opp x ≠ x) ∧
    ∀ x y, G.Adj x y ↔ y ≠ x ∧ y ≠ opp x

variable [DecidableEq V] [DecidableRel G.Adj]

local notation "N" => G.neighborFinset
local notation "q" => Fintype.card V

def Capped : Prop :=
  ∀ x y, G.Adj x y → (N x ∩ N y).card ≤ 2

def Serves (level : ℚ) : Prop :=
  ∀ x, level < score q (N x).card

/-- At a triangle, the union counts at most q and at most six repeats
are seen in the three pairwise intersections combined. -/
theorem triangle_bound (h : Capped G) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    (N x).card + (N y).card + (N z).card ≤ q + 6 := by
  have a := card_union_add_card_inter (N x) (N y)
  have b := card_union_add_card_inter (N x ∪ N y) (N z)
  rw [union_inter_distrib_right] at b
  have c := card_union_le (N x ∩ N z) (N y ∩ N z)
  have d := card_le_univ ((N x ∪ N y) ∪ N z)
  have xy := h _ _ hxy
  have xz := h _ _ hxz
  have yz := h _ _ hyz
  omega

/-- A sharp upper bound on the weakest arm for any order at least seven.
If all degrees exceed two thirds of the other vertices, every edge lies
in a triangle. Counting all three neighborhoods gives the contradiction. -/
theorem weakest_large (h : Capped G) (hn : 7 ≤ q) :
    ∃ x, score q (N x).card ≤ (13:ℚ)/28 := by
  by_contra bad
  have hi (x : V) : 2*(q-1) < 3*(N x).card :=
    (bipolar_level (by omega) _).mp (lt_of_not_ge (fun u => bad ⟨x,u⟩))
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < q by omega)
  have ax := hi x
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (N x).card by omega)
  have ay := hi y
  have a := card_union_add_card_inter (N x) (N y)
  have b := card_le_univ (N x ∪ N y)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (N x ∩ N y).card by omega)
  obtain ⟨hxz,hyz⟩ := mem_inter.mp hz
  have az := hi z
  have bound := triangle_bound G h ((G.mem_neighborFinset _ _).mp hy)
    ((G.mem_neighborFinset _ _).mp hxz) ((G.mem_neighborFinset _ _).mp hyz)
  omega

theorem order_le_six (h : Capped G) (hs : Serves G (13/28)) : q ≤ 6 := by
  by_contra hn
  obtain ⟨x,hx⟩ := weakest_large G h (by omega)
  exact not_lt_of_ge hx (hs x)

/-- A sub-six link above the wheel threshold has no missing pair. -/
theorem complete_of_small (hn : 2 ≤ q) (hsmall : q < 6)
    (hs : Serves G (29/59)) : Complete G := by
  intro x y
  refine ⟨fun h => h.ne.symm, fun hy => ?_⟩
  have a := (wheel_level hn _).mp (hs x)
  have sub : N x ⊆ univ.erase x := by
    intro t ht
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp ht).ne.symm, mem_univ _⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    omega)
  rw [← G.mem_neighborFinset, eq]
  exact mem_erase.mpr ⟨hy, mem_univ _⟩

theorem common_complete (hc : Complete G) {x y : V} (he : G.Adj x y) :
    (N x ∩ N y).card = q - 2 := by
  have eq : N x ∩ N y = (univ.erase x).erase y := by
    unfold Complete at hc
    ext z
    simp [G.mem_neighborFinset, hc, and_comm]
  rw [eq, card_erase_of_mem (mem_erase.mpr ⟨he.ne.symm, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ]
  omega

/-- At six arms the support bound is saturated on every edge. -/
theorem regular_of_six (hn : q = 6) (h : Capped G) (hs : Serves G (13/28)) :
    (∀ x, (N x).card = 4) ∧ (∀ x y, G.Adj x y → (N x ∩ N y).card = 2) := by
  have lo (x : V) : 4 ≤ (N x).card := by
    have := (bipolar_level (show 2 ≤ q by omega) _).mp (hs x)
    omega
  have edge (x y : V) (e : G.Adj x y) :
      (N x).card = 4 ∧ (N x ∩ N y).card = 2 := by
    have a := card_union_add_card_inter (N x) (N y)
    have b := card_le_univ (N x ∪ N y)
    have c := h _ _ e
    have d := lo x
    have f := lo y
    omega
  refine ⟨fun x => ?_, fun x y e => (edge x y e).2⟩
  have := lo x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N x).card by omega)
  exact (edge x y ((G.mem_neighborFinset _ _).mp hy)).1

-- Reuse the unique missing partner argument from D26, DirectionLink.oct_of_regular.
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


theorem oct_service (hn : q = 6) (h : Capped G) (hs : Serves G (13/28)) :
    Octahedron G ∧ (∀ x, (N x).card = 4) ∧
      (∀ x y, G.Adj x y → (N x ∩ N y).card = 2) := by
  have r := regular_of_six G hn h hs
  exact ⟨oct_of_regular G hn r.1, r⟩

/-- Complete links of orders two through four, and the octahedron, survive. -/
def Shape : Prop := (q ≤ 4 ∧ Complete G) ∨ Octahedron G

theorem classify (hn : 2 ≤ q) (h : Capped G) (hs : Serves G (29/59)) :
    Shape G := by
  have hh : Serves G (13/28) :=
    fun x => lt_trans (show (13:ℚ)/28 < 29/59 by norm_num) (hs x)
  have maxq := order_le_six G h hh
  by_cases h6 : q = 6
  · exact Or.inr (oct_service G h6 h hh).1
  have complete := complete_of_small G hn (by omega) hs
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < q by omega)
  have lo := (wheel_level hn _).mp (hs x)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N x).card by omega)
  have e := (G.mem_neighborFinset _ _).mp hy
  have bound := h x y e
  rw [common_complete G complete e] at bound
  exact Or.inl ⟨by omega, complete⟩

theorem half_classify (hn : 2 ≤ q) (h : Capped G) (hs : Serves G (1/2)) :
    Shape G :=
  classify G hn h (fun x => lt_trans (show (29:ℚ)/59 < 1/2 by norm_num) (hs x))

/-- Converse for the octahedron. Reuse D26's two-neighbor calculation. -/
theorem oct_valid (h : Octahedron G) : Capped G ∧ Serves G (1/2) := by
  obtain ⟨hn, o, inv, der, edge⟩ := h
  have hc (x : V) : (N x).card = 4 := by
    have row : N x = (univ.erase x).erase (o x) := by
      ext z
      simp [G.mem_neighborFinset, edge, and_comm]
    rw [row, card_erase_of_mem (mem_erase.mpr ⟨der x, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, hn]
  refine ⟨?_, fun x => (half (by omega) _).mpr ?_⟩
  · intro x y hxy
    have eq : N x ∩ N y = ((N x).erase y).erase (o y) := by
      ext z
      rw [mem_inter, mem_erase, mem_erase, G.mem_neighborFinset y, edge]
      exact ⟨fun ⟨a,b,c⟩ => ⟨c,b,a⟩, fun ⟨a,b,c⟩ => ⟨c,b,a⟩⟩
    have hy : y ∈ N x := (G.mem_neighborFinset _ _).mpr hxy
    have hoy : o y ∈ (N x).erase y := by
      rw [mem_erase, G.mem_neighborFinset, edge]
      exact ⟨der y, ((edge y x).mp hxy.symm).2.symm, fun e => hxy.ne (inv.injective e).symm⟩
    rw [eq, card_erase_of_mem hoy, card_erase_of_mem hy, hc]
  · rw [hc, hn]
    decide

theorem valid (hn : 2 ≤ q) (shape : Shape G) :
    Capped G ∧ Serves G (1/2) := by
  rcases shape with ⟨size, hc⟩ | ho
  · constructor
    · intro x y e
      rw [common_complete G hc e]
      omega
    intro x
    have row : N x = univ.erase x := by
      unfold Complete at hc
      ext z
      simp [G.mem_neighborFinset, hc]
    rw [row, card_erase_of_mem (mem_univ _), card_univ]
    exact (half hn _).mpr (by omega)
  exact oct_valid G ho

/-- Exact classification with no prior upper bound. -/
theorem half_iff (hn : 2 ≤ q) :
    Capped G ∧ Serves G (1/2) ↔ Shape G :=
  ⟨fun hs => half_classify G hn hs.1 hs.2, valid G hn⟩

/-- The lower threshold is sufficient and sharp. -/
theorem wheel_iff (hn : 2 ≤ q) :
    Capped G ∧ Serves G (29/59) ↔ Shape G := by
  refine ⟨fun hs => classify G hn hs.1 hs.2, fun h => ?_⟩
  obtain ⟨hc, hs⟩ := valid G hn h
  exact ⟨hc, fun x => lt_trans (show (29:ℚ)/59 < 1/2 by norm_num) (hs x)⟩

/-- The weakest passing score is the six-arm score. -/
theorem passing_floor (hn : 2 ≤ q) (h : Capped G) (hs : Serves G (1/2)) (x : V) :
    (77:ℚ)/152 ≤ score q (N x).card := by
  have maxq := order_le_six G h
    (fun y => lt_trans (show (13:ℚ)/28 < 1/2 by norm_num) (hs y))
  have hi := (half hn _).mp (hs x)
  have pos : (0 : ℚ) < (↑(16*(q-1)+18*(N x).card) : ℚ) :=
    Nat.cast_pos.mpr (by omega)
  rw [score, div_le_div_iff₀ (by norm_num) pos]
  norm_cast
  omega

/-- Per-arm score errors below 1/152 in either direction preserve
the entire classification, conditional on the common-neighbor bound. -/
theorem stable_half (hn : 2 ≤ q) (h : Capped G) (observed : V → ℚ)
    (err : ∀ x, |observed x - score q (N x).card| < 1/152) :
    (∀ x, 1/2 < observed x) ↔ Shape G := by
  constructor
  · intro passes
    apply classify G hn h
    intro x
    have e := (abs_lt.mp (err x)).2
    have a := sub_lt_iff_lt_add'.mp e
    have b := sub_lt_iff_lt_add.mpr (lt_trans (passes x) a)
    exact lt_trans (show (29:ℚ)/59 < 1/2 - 1/152 by norm_num) b
  intro shape x
  have lo := passing_floor G hn h (valid G hn shape).2 x
  have e := (abs_lt.mp (err x)).1
  have a := lt_sub_iff_add_lt.mp e
  have b := add_le_add_right lo (-(1/152 : ℚ))
  exact lt_of_le_of_lt (by norm_num : (1:ℚ)/2 ≤ -(1/152) + 77/152) (lt_of_le_of_lt b a)

/-- At order five the hub and a four-cycle attain the lower cutoff. -/
def wheel : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ x.val % 2 ≠ y.val % 2)
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    exact .inr (.inr h.symm)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance wheelDec : DecidableRel wheel.Adj := by
  intro x y
  unfold wheel
  dsimp
  infer_instance

theorem wheel_sharp :
    Capped wheel ∧ ¬ Shape wheel ∧
    (∀ x, 29/59 ≤ score 5 (wheel.neighborFinset x).card) ∧
      score 5 (wheel.neighborFinset 1).card = 29/59 := by
  have row : ∀ x, (wheel.neighborFinset x).card = if x.val < 1 then 4 else 3 := by
    simp only [SimpleGraph.neighborFinset_eq_filter]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Capped
    simp only [SimpleGraph.neighborFinset_eq_filter]
    decide
  · rintro (h | h) <;> have := h.1 <;> simp at this
  · intro x
    rw [row]
    split <;> norm_num [score]
  · rw [row]
    norm_num [score]

-- The D26 pentagonal bipyramid is a sharp witness for orders above six.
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

theorem bipolar_sharp :
    Capped bipolar ∧ (∀ x, 13/28 ≤ score 7 (bipolar.neighborFinset x).card) ∧
      score 7 (bipolar.neighborFinset 2).card = 13/28 := by
  have row : ∀ x, (bipolar.neighborFinset x).card = if x.val < 2 then 5 else 4 := by
    simp only [SimpleGraph.neighborFinset_eq_filter]
    decide
  refine ⟨?_, ?_, ?_⟩
  · unfold Capped
    simp only [SimpleGraph.neighborFinset_eq_filter]
    decide
  · intro x
    rw [row]
    split <;> norm_num [score]
  · rw [row]
    norm_num [score]

end ServiceLink

#print axioms ServiceLink.half
#print axioms ServiceLink.weakest_large
#print axioms ServiceLink.order_le_six
#print axioms ServiceLink.complete_of_small
#print axioms ServiceLink.oct_service
#print axioms ServiceLink.half_iff
#print axioms ServiceLink.wheel_iff
#print axioms ServiceLink.stable_half
#print axioms ServiceLink.wheel_sharp
#print axioms ServiceLink.bipolar_sharp
