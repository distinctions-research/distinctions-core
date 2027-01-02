module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Third returns on the contact graph
The two physical inputs are A3 (signed leading Bell margins) and Delivered
(capacity for actual assignments). No maximum degree hypothesis is used.
-/

open Finset SimpleGraph

namespace Turns

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

local notation "N" => G.neighborFinset

def diag (u v : V) : Finset V := N u ∩ N v
local notation "D" => diag G

/-- Diagonal repeated assignments and simple bypasses are actually delivered.
Only when the two intermediates are unique do we need the joint restriction. -/
def Delivered : Prop :=
  ∀ x z : V, x ≠ z → ∀ b ∈ D x z, ∀ a ∈ D x z, a ≠ b →
    ∃ P : Finset (V × V), P.card ≤ 2 ∧
      (∀ h ∈ D x z, h ≠ b → h ≠ a → (h,h) ∈ P) ∧
      ((D x z).card = 2 →
       ∀ c ∈ N x, ∀ d ∈ N z, c ≠ b → c ≠ a → d ≠ b → d ≠ a → c ≠ d →
       ∀ w ∈ D c d, w ≠ x → w ≠ z → (c,d) ∈ P)

theorem diag_cap (h : Delivered G) {x z : V} (hne : x ≠ z) :
    (D x z).card ≤ 4 := by
  by_contra! high
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (D x z).card by omega)
  have c := card_erase_add_one hb
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((D x z).erase b).card by omega)
  have d := card_erase_add_one ha
  obtain ⟨P,hP,hd,-⟩ := h x z hne b hb a (mem_erase.mp ha).2 (mem_erase.mp ha).1
  have e : (((D x z).erase b).erase a).card ≤ P.card := by
    apply card_le_card_of_injOn (fun t => (t,t))
    · intro t ht
      obtain ⟨ta,tb⟩ := mem_erase.mp ht
      exact hd t (mem_erase.mp tb).2 (mem_erase.mp tb).1 ta
    · intro i _ j _ hij
      exact congrArg Prod.fst hij
  omega

def row (b x : V) := (N b).erase x
def one (b x : V) := (row G b x).filter fun z => (D x z).card = 1
def two (b x : V) := (row G b x).filter fun z => (D x z).card = 2
def extra (b x : V) := (row G b x).filter fun z => 3 ≤ (D x z).card
def four (b x : V) := (row G b x).filter fun z => (D x z).card = 4

/-- 7616 = 1809 + 5807. The count of four is already included in extra.
We only invoke the margin once the maximum diagonal count of four is proved. -/
def A3 : Prop :=
  ∀ b : V, 2 ≤ (N b).card → ∀ x ∈ N b,
    56 * (one G b x).card + 1809 * (extra G b x).card +
      5807 * (four G b x).card < 16 * (two G b x).card

theorem estimates (h : A3 G) {b x : V} (hb : 2 ≤ (N b).card) (hx : x ∈ N b) :
    7*((N b).card - 1) < 9*(two G b x).card ∧
    1825*(extra G b x).card < 16*((N b).card - 1) := by
  have part : row G b x ⊆ one G b x ∪ two G b x ∪ extra G b x := by
    intro z hz
    have hzb := (G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2
    have post : 0 < (D x z).card := card_pos.mpr ⟨b, mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hx).symm,
       (G.mem_neighborFinset _ _).mpr hzb.symm⟩⟩
    simp only [one,two,extra,mem_union,mem_filter,hz,true_and]
    omega
  have a := card_le_card part
  have c := card_union_le (one G b x ∪ two G b x) (extra G b x)
  have d := card_union_le (one G b x) (two G b x)
  have e : two G b x ∪ extra G b x ⊆ row G b x :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have f := card_le_card e
  have g : Disjoint (two G b x) (extra G b x) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ha : (D x i).card = 2 := (mem_filter.mp hi).2
    have hc : 3 ≤ (D x i).card := (mem_filter.mp hj).2
    omega
  rw [card_union_of_disjoint g] at f
  have k : (row G b x).card = (N b).card - 1 := card_erase_of_mem hx
  have m := h b hb x hx
  omega


def suspect (b x : V) := (extra G x b).biUnion fun a => (D b a).erase x
def kept (b x : V) := two G b x \ suspect G b x
local notation "K" => kept G

theorem suspect_bound (h : Delivered G) {b x : V} (hxb : x ∈ N b) :
    (suspect G b x).card ≤ 3 * (extra G x b).card := by
  unfold suspect
  apply le_trans card_biUnion_le
  calc
    _ ≤ ∑ _a ∈ extra G x b, 3 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨ar,ad⟩ := mem_filter.mp ha
      have hb := (mem_erase.mp ar).1
      have cap := diag_cap G h hb.symm
      have hx : x ∈ D b a := mem_inter.mpr ⟨hxb,
        (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp
          (mem_erase.mp ar).2).symm⟩
      have size := card_erase_add_one hx
      omega
    _ = _ := by simp [Nat.mul_comm]

theorem split_diag {x z a b : V} (ha : a ∈ D x z) (hb : b ∈ D x z)
    (hne : a ≠ b) (hsize : (D x z).card ≤ 2) :
    D x z = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset ha (singleton_subset_iff.mpr hb)
  · simpa [hne] using hsize

theorem flip {x z a b : V} (ha : a ∈ D x z) (hb : b ∈ D x z) :
    x ∈ D a b ∧ z ∈ D a b := by
  have f {u v : V} (hu : u ∈ N v) := (G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp hu).symm
  exact ⟨mem_inter.mpr ⟨f (mem_inter.mp ha).1, f (mem_inter.mp hb).1⟩,
    mem_inter.mpr ⟨f (mem_inter.mp ha).2, f (mem_inter.mp hb).2⟩⟩

theorem kept_data {b x z : V} (hx : x ∈ N b) (hz : z ∈ K b x) :
    z ∈ N b ∧ z ≠ x ∧ (D x z).card = 2 ∧
      ∃ a, a ≠ b ∧ D x z = {b,a} ∧ D b a = {x,z} := by
  obtain ⟨ht,hs⟩ := mem_sdiff.mp hz
  obtain ⟨hr,hd⟩ := mem_filter.mp ht
  obtain ⟨hne,hz'⟩ := mem_erase.mp hr
  have f {u v : V} (hu : u ∈ N v) := (G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp hu).symm
  have hb : b ∈ D x z := mem_inter.mpr ⟨f hx,f hz'⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((D x z).erase b).card by
    rw [card_erase_of_mem hb,hd]; decide)
  obtain ⟨ab,ad⟩ := mem_erase.mp ha
  have ex := flip G hb ad
  have alt : (D b a).card ≤ 2 := by
    by_contra! hi
    apply hs
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr
      ⟨mem_erase.mpr ⟨ab,(mem_inter.mp ad).1⟩,hi⟩,mem_erase.mpr ⟨hne,ex.2⟩⟩
  exact ⟨hz',hne,hd,a,ab,split_diag G hb ad ab.symm hd.le,
    split_diag G ex.1 ex.2 hne.symm alt⟩


/-- The witness on the unused side of a square. -/
def Replies (b x z : V) (p : V × V) : Prop :=
  ∃ w ∈ K b x ∩ K b z, D b p.1 = {x,w} ∧ D b p.2 = {z,w}

def Contains (b a x z : V) (P : Finset (V × V)) : Prop :=
  ∀ c ∈ N x, ∀ d ∈ N z, c ≠ b → c ≠ a → d ≠ b → d ≠ a → c ≠ d →
    ∀ w ∈ D c d, w ≠ x → w ≠ z → (c,d) ∈ P

theorem witness_exists {b x z a : V} {P : Finset (V × V)}
    (hx : x ∈ N b) (hz : z ∈ K b x) (ha : D x z = {b,a}) (hba : D b a = {x,z})
    (hP : Contains G b a x z P) (w : V) :
    ∃ p : V × V, w ∈ K b x ∩ K b z → p ∈ P ∧ D b p.1 = {x,w} ∧ D b p.2 = {z,w} := by
  have hz' := (kept_data G hx hz).1
  by_cases hw : w ∈ K b x ∩ K b z
  · obtain ⟨w₁,w₂⟩ := mem_inter.mp hw
    obtain ⟨-,wx,-,c,cb,hc,hbc⟩ := kept_data G hx w₁
    obtain ⟨-,wz,-,d,db,hd',hbd⟩ := kept_data G hz' w₂
    have ca : c ≠ a := by
      intro eq
      have hw' : w ∈ D b a := by rw [← eq,hbc]; simp
      simp [hba,wx,wz] at hw'
    have da : d ≠ a := by
      intro eq
      have hw' : w ∈ D b a := by rw [← eq,hbd]; simp
      simp [hba,wx,wz] at hw'
    have cxw : c ∈ D x w := by rw [hc]; simp
    have dzw : d ∈ D z w := by rw [hd']; simp
    obtain ⟨cx,cw⟩ := mem_inter.mp cxw
    obtain ⟨dz,dw⟩ := mem_inter.mp dzw
    have cd : c ≠ d := by
      intro eq
      have cxz : c ∈ D x z := mem_inter.mpr ⟨cx,eq.symm ▸ dz⟩
      simp [ha,cb,ca] at cxz
    have hwd : w ∈ D c d := mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp cw).symm,
      (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp dw).symm⟩
    exact ⟨(c,d),fun _ => ⟨hP c cx d dz cb ca db da cd w hwd wx wz,hbc,hbd⟩⟩
  · exact ⟨(x,z),fun hn => (hw hn).elim⟩


theorem kept_cap (h : Delivered G) {b x z : V} (hx : x ∈ N b) (hz : z ∈ K b x) :
    (K b x ∩ K b z).card ≤ 2 := by
  obtain ⟨-,zx,hd,a,ab,ha,hba⟩ := kept_data G hx hz
  obtain ⟨P,cP,-,hP⟩ := h x z zx.symm b (by rw [ha]; simp)
    a (by rw [ha]; simp) ab
  have witness := witness_exists G hx hz ha hba (hP hd)
  let f := fun w => (witness w).choose
  have spec (w : V) (hw : w ∈ K b x ∩ K b z) :
      f w ∈ P ∧ D b (f w).1 = {x,w} :=
    ⟨((witness w).choose_spec hw).1,((witness w).choose_spec hw).2.1⟩
  apply le_trans _ cP
  apply card_le_card_of_injOn f
  · exact fun i hi => (spec i hi).1
  · intro i hi j hj e
    have ne := (kept_data G hx (mem_inter.mp hi).1).2.1
    have hr : i ∈ D b (f i).1 := by rw [(spec i hi).2]; simp
    rw [e,(spec j hj).2] at hr
    simpa [ne] using hr

theorem high_degree (h : Delivered G) (t : A3 G) {b x : V} (hb : 2 ≤ (N b).card)
    (hx : x ∈ N b) (maxb : (N x).card ≤ (N b).card) :
    3*((N b).card - 1) < 4*(K b x).card := by
  have lo := (estimates G t hb hx).1
  have hxb := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hx).symm
  have up : 1825*(extra G x b).card < 16*((N b).card - 1) := by
    by_cases qx : 2 ≤ (N x).card
    · have r := (estimates G t qx hxb).2
      omega
    · have c : (extra G x b).card ≤ ((N x).erase b).card := card_filter_le _ _
      rw [card_erase_of_mem hxb] at c
      omega
  have cut := suspect_bound G h hx
  have r : (two G b x).card ≤ (K b x).card + (suspect G b x).card :=
    card_le_card_sdiff_add_card
  omega

theorem maximum_bound (h : Delivered G) (t : A3 G) (b : V)
    (maxb : ∀ x, (N x).card ≤ (N b).card) : (N b).card ≤ 6 := by
  by_contra! hi
  have hb : 2 ≤ (N b).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (N b).card by omega)
  have xlo := high_degree G h t hb hx (maxb x)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (K b x).card by omega)
  have hz' := (kept_data G hx hz).1
  have zlo := high_degree G h t hb hz' (maxb z)
  have cap := kept_cap G h hx hz
  have u := card_union_add_card_inter (K b x) (K b z)
  have s : K b x ∪ K b z ⊆ N b := union_subset
    (fun _ hw => (kept_data G hx hw).1) (fun _ hw => (kept_data G hz' hw).1)
  have c := card_le_card s
  omega

theorem degree_bound (h : Delivered G) (t : A3 G) (b : V) : (N b).card ≤ 6 := by
  obtain ⟨c,-,hc⟩ := exists_max_image (univ : Finset V)
    (fun i => (N i).card) ⟨b,mem_univ _⟩
  exact le_trans (hc b (mem_univ _)) (maximum_bound G h t c (fun x => hc x (mem_univ _)))


theorem no_alias (h : Delivered G) (t : A3 G) {x z : V} (xz : x ≠ z) :
    (D x z).card ≤ 2 := by
  by_contra! bad
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (D x z).card by omega)
  have f {u v : V} (hu : u ∈ N v) := (G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp hu).symm
  have hx := f (mem_inter.mp hb).1
  have hz := f (mem_inter.mp hb).2
  have he : z ∈ extra G b x := mem_filter.mpr ⟨mem_erase.mpr ⟨xz.symm,hz⟩,bad⟩
  have lo := card_pos.mpr (show (extra G b x).Nonempty from ⟨z,he⟩)
  have two' : 2 ≤ (N b).card := by
    have c := card_pos.mpr (show ((N b).erase x).Nonempty from
      ⟨z,mem_erase.mpr ⟨xz.symm,hz⟩⟩)
    rw [card_erase_of_mem hx] at c
    omega
  have e := (estimates G t two' hx).2
  have g := degree_bound G h t b
  omega

theorem link_eq (h : Delivered G) (t : A3 G) (b x : V) :
    K b x = two G b x := by
  have empty : extra G x b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hr,hm⟩ := mem_filter.mp hj
    have hi := no_alias G h t (mem_erase.mp hr).1.symm
    omega
  simp [kept,suspect,empty]

theorem link_high (h : Delivered G) (t : A3 G) {b x : V} (hb : 2 ≤ (N b).card)
    (hx : x ∈ N b) : 7*((N b).card - 1) < 9*(K b x).card := by
  rw [link_eq G h t]
  exact (estimates G t hb hx).1

theorem link_small (h : Delivered G) (t : A3 G) {b : V} (hb : 2 ≤ (N b).card)
    (hs : (N b).card < 6) {x : V} (hx : x ∈ N b) : K b x = (N b).erase x := by
  have d := link_high G h t hb hx
  have sub : K b x ⊆ (N b).erase x := by
    intro z hz
    obtain ⟨hz',hne,-⟩ := kept_data G hx hz
    exact mem_erase.mpr ⟨hne,hz'⟩
  apply eq_of_subset_of_card_le sub
  rw [card_erase_of_mem hx]
  omega

theorem order_four_or_six (h : Delivered G) (t : A3 G) (b : V) :
    (N b).card ≤ 4 ∨ (N b).card = 6 := by
  have d := degree_bound G h t b
  by_contra! neg
  have hb : 2 ≤ (N b).card := by omega
  have hs : (N b).card < 6 := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (N b).card by omega)
  have fx := link_small G h t hb hs hx
  have dx := card_erase_add_one hx
  rw [← fx] at dx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (K b x).card by omega)
  have hz' := (kept_data G hx hz).1
  have fz := link_small G h t hb hs hz'
  have dz := card_erase_add_one hz'
  rw [← fz] at dz
  have cap := kept_cap G h hx hz
  have u := card_union_add_card_inter (K b x) (K b z)
  have s : K b x ∪ K b z ⊆ N b := union_subset
    (fun _ hw => (kept_data G hx hw).1) (fun _ hw => (kept_data G hz' hw).1)
  have c := card_le_card s
  omega

theorem link_six (h : Delivered G) (t : A3 G) {b : V} (hb : (N b).card = 6)
    {x : V} (hx : x ∈ N b) :
    (K b x).card = 4 ∧ ∀ z ∈ K b x, (K b x ∩ K b z).card = 2 := by
  have hb' : 2 ≤ (N b).card := by omega
  have dx := link_high G h t hb' hx
  have edge (z : V) (hz : z ∈ K b x) :
      (K b x).card = 4 ∧ (K b x ∩ K b z).card = 2 := by
    have hz' := (kept_data G hx hz).1
    have dz := link_high G h t hb' hz'
    have cap := kept_cap G h hx hz
    have u := card_union_add_card_inter (K b x) (K b z)
    have s : K b x ∪ K b z ⊆ N b := union_subset
      (fun _ hw => (kept_data G hx hw).1) (fun _ hw => (kept_data G hz' hw).1)
    have c := card_le_card s
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (K b x).card by omega)
  exact ⟨(edge z hz).1,fun w hw => (edge w hw).2⟩

theorem opposite (h : Delivered G) (t : A3 G) {b : V} (hb : (N b).card = 6)
    {x : V} (hx : x ∈ N b) :
    ∃! z, z ∈ N b ∧ z ≠ x ∧ z ∉ K b x := by
  have sub : K b x ⊆ (N b).erase x := by
    intro z hz
    obtain ⟨hz',hne,-⟩ := kept_data G hx hz
    exact mem_erase.mpr ⟨hne,hz'⟩
  have d := (link_six G h t hb hx).1
  have c := card_sdiff_add_card_eq_card sub
  rw [card_erase_of_mem hx,hb,d] at c
  obtain ⟨y,hy⟩ := card_eq_one.mp
    (show ((N b).erase x \ K b x).card = 1 by omega)
  have iff (z : V) : z ∈ N b ∧ z ≠ x ∧ z ∉ K b x ↔ z = y := by
    rw [← mem_singleton,← hy,mem_sdiff,mem_erase]
    tauto
  exact ⟨y,(iff y).mpr rfl,fun z hz => (iff z).mp hz⟩


theorem two_replies (h : Delivered G) (t : A3 G) {b x z a : V} {P : Finset (V × V)}
    (hb : (N b).card = 6) (hx : x ∈ N b) (hz : z ∈ K b x)
    (ha : D x z = {b,a}) (hba : D b a = {x,z}) (cP : P.card ≤ 2)
    (hP : Contains G b a x z P) :
    P.card = 2 ∧ ∀ p ∈ P, Replies G b x z p := by
  have witness := witness_exists G hx hz ha hba hP
  let f := fun w => (witness w).choose
  let A := K b x ∩ K b z
  have spec (w : V) (hw : w ∈ A) :
      f w ∈ P ∧ D b (f w).1 = {x,w} ∧ D b (f w).2 = {z,w} :=
    (witness w).choose_spec hw
  have inj : Set.InjOn f ↑A := by
    intro i hi j hj e
    have ne := (kept_data G hx (mem_inter.mp hi).1).2.1
    have hr : i ∈ D b (f i).1 := by rw [(spec i hi).2.1]; simp
    rw [e,(spec j hj).2.1] at hr
    simpa [ne] using hr
  have size : (A.image f).card = 2 := by
    rw [card_image_of_injOn inj]
    exact (link_six G h t hb hx).2 z hz
  have sub : A.image f ⊆ P := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    exact (spec w hw).1
  have eq := eq_of_subset_of_card_le sub (by omega)
  rw [← eq]
  refine ⟨size, ?_⟩
  intro p hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  exact ⟨w,hw,(spec w hw).2⟩

theorem agreement (h : Delivered G) (t : A3 G) {b x z a : V}
    (hb : (N b).card = 6) (ha' : (N a).card = 6)
    (hx : x ∈ N b) (hz : z ∈ K b x) (ha : D x z = {b,a}) (ab : a ≠ b) :
    ∃ P : Finset (V × V), P.card = 2 ∧ Contains G b a x z P ∧
      ∀ p ∈ P, Replies G b x z p ∧ Replies G a x z p := by
  obtain ⟨-,zx,hd,-⟩ := kept_data G hx hz
  have mb : b ∈ D x z := by rw [ha]; simp
  have ma : a ∈ D x z := by rw [ha]; simp
  obtain ⟨P,cP,-,hP⟩ := h x z zx.symm b mb a ma ab
  have hpb : Contains G b a x z P := hP hd
  have hpa : Contains G a b x z P :=
    fun c cx d dz ca cb da db cd => hpb c cx d dz cb ca db da cd
  have e := flip G mb ma
  have hba := split_diag G e.1 e.2 zx.symm (no_alias G h t ab.symm)
  have e' := flip G ma mb
  have hab := split_diag G e'.1 e'.2 zx.symm (no_alias G h t ab)
  have aux := two_replies G h t hb hx hz ha hba cP hpb
  have hax := (mem_inter.mp e'.1).1
  have haz : z ∈ K a x := by
    rw [link_eq G h t]
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨zx,(mem_inter.mp e'.2).1⟩,hd⟩
  have ha₂ := split_diag G ma mb ab hd.le
  have aux' := two_replies G h t ha' hax haz ha₂ hab cP hpa
  exact ⟨P,aux.1,hpb,fun p hp => ⟨aux.2 p hp,aux'.2 p hp⟩⟩


theorem square_count_le (h : Delivered G) (t : A3 G) {b x : V} (hx : x ∈ N b) :
    (K b x).card ≤ (K x b).card := by
  have witness (z : V) : ∃ a, z ∈ K b x → a ∈ K x b ∧ D b a = {x,z} := by
    by_cases hz : z ∈ K b x
    · obtain ⟨-,zx,-,a,ab,ha,hba⟩ := kept_data G hx hz
      have ax : a ∈ N x := (mem_inter.mp (show a ∈ D x z by rw [ha]; simp)).1
      refine ⟨a,fun _ => ⟨?_,hba⟩⟩
      rw [link_eq G h t]
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ab,ax⟩,by rw [hba]; simp [zx.symm]⟩
    exact ⟨x,fun he => (hz he).elim⟩
  let f := fun z => (witness z).choose
  have spec (z : V) (hz : z ∈ K b x) : f z ∈ K x b ∧ D b (f z) = {x,z} :=
    (witness z).choose_spec hz
  apply card_le_card_of_injOn f
  · exact fun i hi => (spec i hi).1
  · intro i hi j hj e
    have ne := (kept_data G hx hi).2.1
    have hr : i ∈ D b (f i) := by rw [(spec i hi).2]; simp
    rw [e,(spec j hj).2] at hr
    simpa [ne] using hr

theorem edge_type (h : Delivered G) (t : A3 G) {b x : V} (hx : x ∈ N b) :
    (N b).card = (N x).card := by
  have hxb := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hx).symm
  have e := square_count_le G h t hx
  have e' := square_count_le G h t hxb
  have spec {u v : V} (hv : v ∈ N u) :
      ((N u).card ≤ 4 ∧ (K u v).card + 1 = (N u).card) ∨
      ((N u).card = 6 ∧ (K u v).card = 4) := by
    rcases order_four_or_six G h t u with hu|hu
    · left
      refine ⟨hu,?_⟩
      by_cases hi : 2 ≤ (N u).card
      · rw [link_small G h t hi (by omega) hv]
        exact card_erase_add_one hv
      · have sc : K u v ⊆ (N u).erase v := by
          intro w hw
          obtain ⟨hw',hne,-⟩ := kept_data G hv hw
          exact mem_erase.mpr ⟨hne,hw'⟩
        have p := card_le_card sc
        have q := card_erase_add_one hv
        omega
    exact .inr ⟨hu,(link_six G h t hu hv).1⟩
  have rb := spec hx
  have rx := spec hxb
  omega

theorem component_type (h : Delivered G) (t : A3 G) {b x : V} (r : Relation.ReflTransGen G.Adj b x) :
    (N b).card = (N x).card := by
  induction r with
  | refl => rfl
  | tail _ e ih => exact Eq.trans ih (edge_type G h t ((G.mem_neighborFinset _ _).mpr e))

end Turns

#print axioms Turns.diag_cap
#print axioms Turns.kept_cap
#print axioms Turns.high_degree
#print axioms Turns.degree_bound
#print axioms Turns.no_alias
#print axioms Turns.link_small
#print axioms Turns.order_four_or_six
#print axioms Turns.link_six
#print axioms Turns.opposite
#print axioms Turns.agreement
#print axioms Turns.component_type
