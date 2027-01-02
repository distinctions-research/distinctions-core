module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Tauto

/-!
# Recovering a multigraph from binary edge encounters

A legal edge bears two different names. Two edges have an encounter
when they share exactly one name. Repeated edges (parallel copies) are
allowed and retain their labels. The observation supplies only this
binary relation on labels.

A connected graph with at least five names is determined up to renaming.
The argument uses cuts of size at most four and needs no finiteness axiom.
-/

@[expose] public section

namespace Sockets
variable {E V W : Type*}

/-- Incidence, looplessness and connectedness by cuts. -/
structure Graph (E V : Type*) where
  touches : V → E → Prop
  ends : ∀ i, ∃ a b, a ≠ b ∧ ∀ x, touches x i ↔ x = a ∨ x = b
  connected : ∀ S : V → Prop, (∀ i x y, touches x i → touches y i → (S x ↔ S y)) →
    ∀ x y, S x ↔ S y

def Graph.encounter (G : Graph E V) (i j : E) :=
  ∃! x, G.touches x i ∧ G.touches x j

/-- In the finite case, use `Net.five` to supply the size condition. -/
structure Net (E V : Type*) extends Graph E V where
  fresh : ∀ a b c d : V, ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d

namespace Net
variable (G : Net E V) (H : Net E W) {a b c d : V} {i j k : E}

def Ends (i : E) (a b : V) := a ≠ b ∧ ∀ x, G.touches x i ↔ x = a ∨ x = b

abbrev encounter := G.toGraph.encounter

/-- The binary row for a putative pair of names, whether or not present. -/
def row (a b : V) (i : E) := ¬ (G.touches a i ↔ G.touches b i)

theorem swap_ends (h : G.Ends i a b) : G.Ends i b a := by
  exact ⟨h.1.symm, fun x => (h.2 x).trans or_comm⟩

theorem two_ends (hab : a ≠ b) (ha : G.touches a i) (hb : G.touches b i) :
    G.Ends i a b := by
  obtain ⟨x,y,hxy,h⟩ := G.ends i
  rw [h] at ha hb
  exact ⟨hab, fun z => by rw [h]; grind⟩

theorem encounter_eq (hi : G.Ends i a b) : G.encounter i = G.row a b := by
  funext j
  apply propext
  unfold encounter Graph.encounter row
  constructor
  · rintro ⟨x, ⟨hx, h⟩, hu⟩ eq
    have he : G.touches a j ∧ G.touches b j := by
      rcases (hi.2 x).mp hx with rfl|rfl
      · exact ⟨h,eq.mp h⟩
      · exact ⟨eq.mpr h,h⟩
    exact hi.1 ((hu a ⟨(hi.2 a).mpr (.inl rfl), he.1⟩).trans
      (hu b ⟨(hi.2 b).mpr (.inr rfl), he.2⟩).symm)
  · intro h
    by_cases ha : G.touches a j
    · refine ⟨a, ⟨(hi.2 a).mpr (.inl rfl), ha⟩, ?_⟩
      rintro y ⟨hy, hj⟩
      rcases (hi.2 y).mp hy with rfl|rfl
      · rfl
      · exact (h (iff_of_true ha hj)).elim
    · have hb : G.touches b j := by tauto
      refine ⟨b, ⟨(hi.2 b).mpr (.inr rfl), hb⟩, ?_⟩
      rintro y ⟨hy, hj⟩
      rcases (hi.2 y).mp hy with rfl|rfl
      · exact (ha hj).elim
      · rfl

theorem row_cut (h : G.Ends i c d) (hab : a ≠ b) :
    G.row a b i ↔ ¬ ((c = a ∨ c = b) ↔ (d = a ∨ d = b)) := by
  unfold row
  rw [h.2, h.2]
  have := h.1
  grind

private theorem xor_square {p q r s : Prop} (h : ¬(p ↔ q) ↔ ¬(r ↔ s)) :
    (p ↔ r) ↔ (q ↔ s) := by grind

theorem row_injective (hab : a ≠ b) (hcd : c ≠ d) (eq : G.row a b = G.row c d) :
    ∀ x, (x = a ∨ x = b) ↔ (x = c ∨ x = d) := by
  obtain ⟨z,za,zb,zc,zd⟩ := G.fresh a b c d
  let S (x : V) := (x = a ∨ x = b) ↔ (x = c ∨ x = d)
  have hz : S z := by simp [S,za,zb,zc,zd]
  have hinv : ∀ i x y, G.touches x i → G.touches y i → (S x ↔ S y) := by
    intro i x y hx hy
    by_cases hxy : x = y
    · rw [hxy]
    have h := G.two_ends hxy hx hy
    have he := congrFun eq i
    have hh := (G.row_cut h hab).symm.trans ((iff_of_eq he).trans (G.row_cut h hcd))
    exact xor_square hh
  exact fun x => (G.connected S hinv z x).mp hz

theorem recover_pair (hab : a ≠ b) :
    G.encounter i = G.row a b ↔ G.Ends i a b := by
  refine ⟨fun eq => ?_, G.encounter_eq⟩
  obtain ⟨x,y,h⟩ := G.ends i
  have H : G.Ends i x y := h
  rw [G.encounter_eq H] at eq
  exact ⟨hab, fun z => (h.2 z).trans (G.row_injective h.1 hab eq z)⟩

/-- Equal rows detect exactly the parallel copies. -/
theorem parallel_iff :
    G.encounter i = G.encounter j ↔ ∀ v, G.touches v i ↔ G.touches v j := by
  obtain ⟨a,b,h⟩ := G.ends j
  rw [G.encounter_eq (show G.Ends j a b from h), G.recover_pair h.1]
  exact ⟨fun h' v => (h'.2 v).trans (h.2 v).symm, fun e => ⟨h.1,fun v => (e v).trans (h.2 v)⟩⟩

theorem crossing {S : V → Prop} (ha : S a) (hb : ¬ S b) :
    ∃ i x y, G.touches x i ∧ G.touches y i ∧ S x ∧ ¬ S y := by
  by_contra no
  apply hb
  refine (G.connected S ?_ a b).mp ha
  intro i x y hx hy
  constructor
  · intro h
    by_contra n
    exact no ⟨i,x,y,hx,hy,h,n⟩
  · intro h
    by_contra n
    exact no ⟨i,y,x,hy,hx,h,n⟩

theorem incident (a : V) : ∃ i, G.touches a i := by
  obtain ⟨z,h,_⟩ := G.fresh a a a a
  obtain ⟨i,x,y,hx,_,rfl,_⟩ := G.crossing (S := fun u => u = a) rfl h
  exact ⟨i,hx⟩

theorem other (ha : G.touches a i) : ∃ b, G.Ends i a b := by
  obtain ⟨x,y,h⟩ := G.ends i
  rcases (h.2 a).mp ha with rfl|rfl
  · exact ⟨y,h⟩
  · exact ⟨x,G.swap_ends h⟩

theorem adjacent (i : E) : ∃ j, G.encounter i j := by
  obtain ⟨a,b,h⟩ := G.ends i
  obtain ⟨z,za,zb,_⟩ := G.fresh a b a b
  obtain ⟨j,x,y,hx,hy,sx,sy⟩ := G.crossing (S := fun u => u = a ∨ u = b)
    (a := a) (.inl rfl) (b := z) (by simp [za,zb])
  have hxy : x ≠ y := fun eq => sy (eq ▸ sx)
  refine ⟨j, ?_⟩
  rw [G.encounter_eq (show G.Ends i a b from h), G.row_cut (G.two_ends hxy hx hy) h.1]
  exact fun he => sy (he.mp sx)

theorem wedge (h : G.encounter i j) :
    ∃ a b c, G.Ends i a b ∧ G.Ends j a c ∧ b ≠ c := by
  obtain ⟨a,⟨hi,hj⟩,hu⟩ := h
  obtain ⟨b,hb⟩ := G.other hi
  obtain ⟨c,hc⟩ := G.other hj
  refine ⟨a,b,c,hb,hc,?_⟩
  rintro rfl
  exact hb.1.symm (hu b ⟨(hb.2 b).mpr (.inr rfl),(hc.2 b).mpr (.inr rfl)⟩)

/-- A triangle closes exactly when the third row is the XOR of the first two. -/
theorem triangle_iff (hi : G.Ends i a b) (hj : G.Ends j a c) (hbc : b ≠ c) :
    G.encounter k = (fun t => ¬ (G.encounter i t ↔ G.encounter j t)) ↔ G.Ends k b c := by
  rw [G.encounter_eq hi, G.encounter_eq hj, ← G.recover_pair hbc]
  suffices (fun t => ¬ (G.row a b t ↔ G.row a c t)) = G.row b c by rw [this]
  funext t
  apply propext
  unfold row
  grind

/-- A predicate on the reported table alone. It recovers the entire star
of the shared endpoint of i and j. -/
def star (A : E → E → Prop) (i j k : E) :=
  A k = A i ∨ A k = A j ∨
    (A i k ∧ A j k ∧ A k ≠ (fun t => ¬ (A i t ↔ A j t)))

theorem star_iff (hi : G.Ends i a b) (hj : G.Ends j a c) (hbc : b ≠ c) :
    star G.encounter i j k ↔ G.touches a k := by
  unfold star
  rw [ne_eq, G.triangle_iff hi hj hbc, G.encounter_eq hi, G.encounter_eq hj,
    G.recover_pair hi.1, G.recover_pair hj.1]
  unfold row
  have happens : ∀ x y, G.Ends k x y → G.touches x k :=
    fun x _ h => (h.2 x).mpr (.inl rfl)
  constructor
  · rintro (h|h|⟨hab,hac,h⟩)
    · exact happens _ _ h
    · exact happens _ _ h
    · by_contra ha
      exact h (G.two_ends hbc (by tauto) (by tauto))
  · intro ha
    by_cases hb : G.touches b k
    · exact .inl (G.two_ends hi.1 ha hb)
    by_cases hc : G.touches c k
    · exact .inr (.inl (G.two_ends hj.1 ha hc))
    exact .inr (.inr ⟨fun he => hb (he.mp ha),fun he => hc (he.mp ha),
      fun h => hb (happens b c h)⟩)

theorem touches_injective : Function.Injective G.touches := by
  intro x y eq
  by_contra hxy
  obtain ⟨z,hx,hy,_⟩ := G.fresh x y x y
  obtain ⟨e,u,v,hu,hv,su,sv⟩ := G.crossing (S := fun t => t = x ∨ t = y)
    (a := x) (.inl rfl) (b := z) (by simp [hx,hy])
  have h := iff_of_eq (congrFun eq e)
  have xy : G.touches x e ∧ G.touches y e := by
    rcases su with rfl|rfl
    · exact ⟨hu,h.mp hu⟩
    · exact ⟨h.mpr hu,hu⟩
  exact sv (((G.two_ends hxy xy.1 xy.2).2 v).mp hv)

/-- Any edge belongs to a wedge. Recover the central star by the
triangle test and the other star by taking its XOR with the observed
row. This includes leaves, even when several edges have the same ends. -/
theorem match_vertex (eq : G.encounter = H.encounter) (v : V) :
    ∃ w, G.touches v = H.touches w := by
  obtain ⟨i,hiv⟩ := G.incident v
  obtain ⟨j,hij⟩ := G.adjacent i
  obtain ⟨a,b,c,hi,hj,hbc⟩ := G.wedge hij
  rw [eq] at hij
  obtain ⟨x,y,z,gi,gj,hyz⟩ := H.wedge hij
  have center : G.touches a = H.touches x := by
    funext k
    apply propext
    rw [← G.star_iff hi hj hbc, ← H.star_iff gi gj hyz, eq]
  rcases (hi.2 v).mp hiv with h|h
  · rw [h]
    exact ⟨x,center⟩
  · rw [h]
    refine ⟨y, ?_⟩
    funext k
    apply propext
    have r := congrFun (congrFun eq i) k
    rw [G.encounter_eq hi, H.encounter_eq gi] at r
    unfold row at r
    rw [center] at r
    grind

/-- Equality of the edge-labelled binary arrays alone forces a unique
renaming that preserves every endpoint of every labelled edge. -/
theorem reconstruct (eq : G.encounter = H.encounter) :
    ∃! f : V ≃ W, ∀ v i, G.touches v i ↔ H.touches (f v) i := by
  choose f hf using G.match_vertex H eq
  choose g hg using H.match_vertex G eq.symm
  have gf : Function.LeftInverse g f :=
    fun v => G.touches_injective ((hf v).trans (hg (f v))).symm
  have fg : Function.RightInverse g f :=
    fun w => H.touches_injective ((hg w).trans (hf (g w))).symm
  refine ⟨⟨f,g,gf,fg⟩, fun v i => iff_of_eq (congrFun (hf v) i), ?_⟩
  intro u hu
  apply Equiv.ext
  intro v
  apply H.touches_injective
  exact (funext fun i => propext (hu v i)).symm.trans (hf v)

/-- No cardinal hypothesis on edge labels is required. -/
theorem five [Fintype V] (h : 5 ≤ Fintype.card V) (a b c d : V) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  classical
  have lt : ({a,b,c,d} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_four h
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨x, by simpa using hx⟩

end Net

namespace Four

/-- Start with the path 2–1–0–3. Close the cycle or repeat its middle
edge. In either case the binary array is a four-cycle. -/
def edge (repeatMiddle : Bool) : Fin 4 → Fin 4 × Fin 4
  | 0 => (0,1)
  | 1 => (1,2)
  | 2 => if repeatMiddle then (0,1) else (2,3)
  | 3 => (3,0)

def hit (b : Bool) (v i : Fin 4) := v = (edge b i).1 ∨ v = (edge b i).2

def graph (b : Bool) : Graph (Fin 4) (Fin 4) where
  touches := hit b
  ends := by
    intro i
    refine ⟨(edge b i).1,(edge b i).2,?_,fun _ => Iff.rfl⟩
    exact (by decide : ∀ (c : Bool) (t : Fin 4), (edge c t).1 ≠ (edge c t).2) b i
  connected := by
    intro S h
    have one := h 0 0 1 (.inl rfl) (.inr rfl)
    have two := h 1 1 2 (.inl rfl) (.inr rfl)
    have three := h 3 3 0 (.inl rfl) (.inr rfl)
    have all (i : Fin 4) : S 0 ↔ S i := by
      match i with
      | 0 => exact Iff.rfl
      | 1 => exact one
      | 2 => exact one.trans two
      | 3 => exact three.symm
    exact fun x y => (all x).symm.trans (all y)

theorem same_table : (graph false).encounter = (graph true).encounter := by
  funext i j
  apply propext
  suffices ∀ i j, (graph false).encounter i j ↔ (graph true).encounter i j from this i j
  unfold Graph.encounter ExistsUnique
  simp only [graph, hit]
  decide

/-- Four names do not suffice in this class, even with fixed labels. -/
theorem sharp :
    ∃ G H : Graph (Fin 4) (Fin 4), G.encounter = H.encounter ∧
      ¬ ∃ f : Fin 4 ≃ Fin 4, ∀ v i, G.touches v i ↔ H.touches (f v) i := by
  refine ⟨graph false, graph true, same_table, ?_⟩
  rintro ⟨f,h⟩
  have hx := (h 0 0).mp (Or.inl rfl)
  have hy : (graph true).touches (f 0) 2 := hx
  have no : ¬ hit false 0 2 := by unfold hit; decide
  exact no ((h 0 2).mpr hy)

end Four
end Sockets
