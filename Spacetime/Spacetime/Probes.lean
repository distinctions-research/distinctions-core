module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Four requests suffice to distinguish phase records

Packets have labels. A symmetric, loop-free table stores their accumulated
pair phases, with zero meaning no edge. At most two nonzero entries per
row are allowed. Any existing edge may be updated, while a new edge is
accepted exactly when both endpoints have room. Refusals leave the table
unchanged. The observable trace consists only of the acceptance bits.

A distinguishing list depends on the two candidate records. No adaptive
readout of the table or its phases is available during the test.
-/

@[expose] public section

namespace PhaseProbe

variable {V A : Type} [DecidableEq V] [AddGroup A]

abbrev Table (V A : Type) := V → V → A

/-- At most one neighbor. -/
def Room (G : Table V A) (i : V) : Prop :=
  ∀ j k, G i j ≠ 0 → G i k ≠ 0 → j = k

/-- The degree bound says that among any three neighbors two coincide. -/
structure Legal (G : Table V A) : Prop where
  sym : ∀ i j, G i j = G j i
  loop : ∀ i, G i i = 0
  bound : ∀ i j k l, G i j ≠ 0 → G i k ≠ 0 → G i l ≠ 0 → j = k ∨ j = l ∨ k = l

structure Request (V A : Type) [Zero A] where
  x : V
  y : V
  d : A
  diff : x ≠ y
  nz : d ≠ 0

variable {G H : Table V A} {i j k l : V}

def Allows (G : Table V A) (i j : V) : Prop :=
  G i j ≠ 0 ∨ (Room G i ∧ Room G j)

def edit (G : Table V A) (i j : V) (d : A) : Table V A := fun x y =>
  if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then G x y + d else G x y

open scoped Classical in
noncomputable def receipts (G : Table V A) : List (Request V A) → List Bool
  | [] => []
  | t :: ts =>
    if Allows G t.x t.y then true :: receipts (edit G t.x t.y t.d) ts
    else false :: receipts G ts

def Agree (G H : Table V A) (n : ℕ) : Prop :=
  ∀ w : List (Request V A), w.length ≤ n → receipts G w = receipts H w

theorem Agree.step {n : ℕ} (h : Agree G H (n+1)) (hij : i ≠ j) {d : A} (hd : d ≠ 0)
    (ha : Allows G i j) :
    Allows H i j ∧ Agree (edit G i j d) (edit H i j d) n := by
  let t : Request V A := ⟨i, j, d, hij, hd⟩
  have e : ∀ w : List (Request V A), w.length ≤ n →
      receipts G (t :: w) = receipts H (t :: w) :=
    fun w hw => h _ (by simpa using hw)
  by_cases hb : Allows H i j
  · refine ⟨hb, fun w hw => ?_⟩
    simpa [receipts, t, ha, hb] using e w hw
  · simpa [receipts, t, ha, hb] using e [] (Nat.zero_le n)

theorem Agree.weaken {m n : ℕ} (h : Agree G H n) (le : m ≤ n) : Agree G H m :=
  fun w hw => h w (hw.trans le)

theorem edit_here (G : Table V A) (i j : V) (d : A) :
    edit G i j d i j = G i j + d := by simp [edit]

theorem away (G : Table V A) {x y : V} (d : A) (hx : i ≠ x) (hy : i ≠ y) :
    edit G x y d i = G i := by
  funext z
  simp [edit, hx, hy]

theorem edit_sym (G : Table V A) (x y : V) (d : A) :
    edit G x y d = edit G y x d := by
  funext u v
  simp only [edit, or_comm]

theorem row (G : Table V A) (d : A) (hij : i ≠ j) (hkj : k ≠ j) :
    edit G i j d i k = G i k := by simp [edit, hij, hkj]

theorem opens (g : Legal G) (hij : i ≠ j) (x : G i j ≠ 0) :
    Room (edit G i j (-G i j)) i := by
  intro k l hk hl
  have nk : k ≠ j := by rintro rfl; simp [edit_here] at hk
  have nl : l ≠ j := by rintro rfl; simp [edit_here] at hl
  rw [row G _ hij nk] at hk
  rw [row G _ hij nl] at hl
  exact ((g.bound i k l j hk hl x).resolve_right (not_or.mpr ⟨nk, nl⟩))

theorem Legal.after (g : Legal G) (hij : i ≠ j) (ha : Allows G i j) (d : A) :
    Legal (edit G i j d) := by
  have localBound {a b : V} (hne : a ≠ b) (h : G a b ≠ 0 ∨ Room G a)
      (x y z : V) (u : edit G a b d a x ≠ 0)
      (v : edit G a b d a y ≠ 0) (w : edit G a b d a z ≠ 0) :
      x = y ∨ x = z ∨ y = z := by
    have old (k : V) (e : edit G a b d a k ≠ 0) (hk : k ≠ b) : G a k ≠ 0 :=
      (row G d hne hk) ▸ e
    rcases h with h | h
    · have all (k : V) (e : edit G a b d a k ≠ 0) : G a k ≠ 0 := by
        by_cases eq : k = b
        · exact eq.symm ▸ h
        · exact old k e eq
      exact g.bound a x y z (all _ u) (all _ v) (all _ w)
    · by_cases hx : x = b
      · by_cases hy : y = b
        · exact .inl (hx.trans hy.symm)
        by_cases hz : z = b
        · exact .inr (.inl (hx.trans hz.symm))
        exact .inr (.inr (h _ _ (old _ v hy) (old _ w hz)))
      by_cases hy : y = b
      · by_cases hz : z = b
        · exact .inr (.inr (hy.trans hz.symm))
        exact .inr (.inl (h _ _ (old _ u hx) (old _ w hz)))
      exact .inl (h _ _ (old _ u hx) (old _ v hy))
  constructor
  · intro x y
    simp only [edit, g.sym x y, and_comm, or_comm]
  · intro x
    have n : ¬ (x = i ∧ x = j) := fun a => hij (a.1.symm.trans a.2)
    simp [edit, n, and_comm, g.loop]
  · intro a x y z
    by_cases hi : a = i
    · subst a
      exact localBound hij (ha.imp_right And.left) x y z
    by_cases hj : a = j
    · subst a
      rw [edit_sym]
      exact localBound hij.symm (ha.imp (by rw [g.sym i j]; exact id) And.right) x y z
    rw [away _ d hi hj]
    exact g.bound a x y z

omit [DecidableEq V] in
theorem Legal.ne (g : Legal G) (h : G i j ≠ 0) : i ≠ j := by
  rintro rfl
  exact h (g.loop _)

omit [DecidableEq V] in
theorem crowded {i j k : V} (h : j ≠ k) (x : G i j ≠ 0) (y : G i k ≠ 0) :
    ¬ Room G i := fun r => h (r _ _ x y)

theorem has_edge (hr : ¬ Room G i) (k : V) :
    ∃ l, l ≠ k ∧ G i l ≠ 0 := by
  by_contra h
  have all (j : V) (x : G i j ≠ 0) : j = k := by
    by_contra hj
    exact h ⟨j, hj, x⟩
  exact hr fun _ _ x y => (all _ x).trans (all _ y).symm

omit [DecidableEq V] in
theorem same_room {G' : Table V A} (e : G' i = G i) (r : Room G i) : Room G' i := by
  unfold Room at *
  rwa [e]

/-- If two vertices are strangers in a saturated row, a request fails.
One cancellation at its destination suffices to arrange acceptance in
the other graph, without touching the tested row. -/
theorem full_rejects (g : Legal G) (r : Room G i) (s : ¬ Room H i)
    (hik : i ≠ k) (z : H i k = 0) (d : A) (hd : d ≠ 0) (h : Agree G H 2) : False := by
  have stop {G' H' : Table V A} (e : Agree G' H' 1)
      (u : G' i = G i) (v : H' i = H i) (p : Allows G' i k) : False := by
    rcases (e.step hik hd p).1 with x | x
    · exact x (by rw [v, z])
    · exact s (same_room v.symm x.1)
  by_cases old : G i k ≠ 0
  · exact stop (h.weaken (by decide)) rfl rfl (.inl old)
  by_cases rk : Room G k
  · exact stop (h.weaken (by decide)) rfl rfl (.inr ⟨r,rk⟩)
  obtain ⟨l,hli,x⟩ := has_edge rk i
  have e := (h.step (g.ne x) (neg_ne_zero.mpr x) (.inl x)).2
  have u := away G (-G k l) hik hli.symm
  exact stop e u (away H _ hik hli.symm) (.inr ⟨same_room u r, opens g (g.ne x) x⟩)

theorem two_requests (empty : ∀ t, G i t = 0)
    (occupied : H i j ≠ 0) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hkl : k ≠ l) (z : H i k = 0) (z' : H i l = 0)
    (rk : Room G k) (rl : Room G l) (h : Agree G H 2) : False := by
  have ri : Room G i := fun _ _ x _ => (x (empty _)).elim
  obtain ⟨_,e⟩ := h.step hik occupied (.inr ⟨ri,rk⟩)
  have ri' : Room (edit G i k (H i j)) i := by
    have q (t : V) (u : edit G i k (H i j) i t ≠ 0) : t = k := by
      by_contra n
      exact u ((row _ _ hik n).trans (empty _))
    exact fun _ _ x y => (q _ x).trans (q _ y).symm
  have rl' := same_room (away G (H i j) hil.symm hkl.symm) rl
  rcases (e.step hil occupied (.inr ⟨ri',rl'⟩)).1 with y | y
  · exact y ((row _ _ hik hkl.symm).trans z')
  · apply crowded hjk _ _ y.1
    · rwa [row _ _ hik hjk]
    · rwa [edit_here, z, zero_add]

variable [Fintype V]

theorem fourth (size : 4 ≤ Fintype.card V) (i j k : V) :
    ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l := by
  by_contra h
  have sub : Finset.univ ⊆ ({i,j,k} : Finset V) := by
    intro l _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra e
    exact h ⟨l, fun a => e (.inl a.symm), fun a => e (.inr (.inl a.symm)),
      fun a => e (.inr (.inr a.symm))⟩
  have b := Finset.card_le_card sub
  rw [Finset.card_univ] at b
  have b₁ := Finset.card_insert_le i {j,k}
  have b₂ := Finset.card_insert_le j {k}
  rw [Finset.card_singleton] at b₂
  omega

/-- When the reference row is empty, prepare two new destinations.
If a candidate is full it has an edge avoiding both i and j.
Cancel it once, making both of its endpoints available. -/
theorem empty_row (size : 4 ≤ Fintype.card V) (g : Legal G)
    (empty : ∀ t, G i t = 0) (occupied : H i j ≠ 0)
    (single : Room H i) (h : Agree G H 3) : False := by
  have other (k : V) (n : j ≠ k) : H i k = 0 := by
    by_contra h'
    exact n (single _ _ occupied h')
  have ready (k : V) (hik : i ≠ k) (hjk : j ≠ k) : Room G k := by
    by_contra full
    obtain ⟨l,hlj,x⟩ := has_edge full j
    have hkl := g.ne x
    have hil : i ≠ l := by
      rintro rfl
      exact x ((g.sym _ _).trans (empty _))
    obtain ⟨_,e⟩ := h.step hkl (neg_ne_zero.mpr x) (.inl x)
    have u := away G (-G k l) hik hil
    have v := away H (-G k l) hik hil
    have rl : Room (edit G k l (-G k l)) l := by
      rw [edit_sym, g.sym k l]
      exact opens g hkl.symm (by rwa [g.sym l k])
    exact two_requests (i := i) (j := j)
      (fun t => by rw [u,empty]) (by rwa [v]) hik hil hjk hkl
      (by rw [v,other k hjk]) (by rw [v,other l hlj.symm])
      (opens g hkl x) rl e
  obtain ⟨k,hik,hjk,_⟩ := fourth size i j j
  obtain ⟨l,hil,hjl,hkl⟩ := fourth size i j k
  exact two_requests empty occupied hik hil hjk hkl (other _ hjk) (other _ hjl)
    (ready k hik hjk) (ready l hil hjl) (h.weaken (by decide))

theorem residual (size : 4 ≤ Fintype.card V) (g : Legal G) (b : Legal H)
    (r : Room G i) (zero : G i j = 0) (x : H i j ≠ 0)
    (h : Agree G H 3) : False := by
  by_cases full : Room H i
  · by_cases emp : ∀ t, G i t = 0
    · exact empty_row size g emp x full h
    obtain ⟨k, y⟩ := not_forall.mp emp
    have hik := g.ne y
    have hjk : j ≠ k := fun a => y (a ▸ zero)
    have z : H i k = 0 := by
      by_contra v
      exact hjk (full _ _ x v)
    obtain ⟨l,hil,hjl,hkl⟩ := fourth size i j k
    have z' : H i l = 0 := by
      by_contra v
      exact hjl (full _ _ x v)
    obtain ⟨_,e⟩ := h.step hik (neg_ne_zero.mpr y) (.inl y)
    have u : edit H i k (-G i k) i j ≠ 0 := by rwa [row _ _ hik hjk]
    have v : edit H i k (-G i k) i k ≠ 0 := by
      rw [edit_here, z, zero_add]
      exact neg_ne_zero.mpr y
    exact full_rejects (g.after hik (.inl y) _) (opens g hik y) (crowded hjk u v)
      hil ((row _ _ hik hkl.symm).trans z') _ x e
  · obtain ⟨k,hkj,hk⟩ := has_edge full j
    obtain ⟨l,hil,hjl,hkl⟩ := fourth size i j k
    have z : H i l = 0 := by
      by_contra v
      exact (b.bound _ _ _ _ x hk v).elim hkj.symm (not_or.mpr ⟨hjl,hkl⟩)
    exact full_rejects g r full hil z _ x (h.weaken (by decide))

/-- Cancel one nonzero entry of a differing pair. If the other record
agrees on the receipt, it retains an edge there. -/
theorem rigid (size : 4 ≤ Fintype.card V) (g : Legal G) (b : Legal H)
    (h : Agree G H 4) : G = H := by
  have test {S T : Table V A} (s : Legal S) (t : Legal T) (a : Agree S T 4)
      (i j : V) (x : S i j ≠ 0) : T i j = S i j := by
    by_contra neq
    have hij := s.ne x
    obtain ⟨ha,e⟩ := a.step hij (neg_ne_zero.mpr x) (.inl x)
    exact residual (j := j) size (s.after hij (.inl x) _) (t.after hij ha _) (opens s hij x)
      (by simp [edit_here]) (by rw [edit_here, ← sub_eq_add_neg]; exact sub_ne_zero.mpr neq) e
  funext i j
  by_cases x : G i j = 0
  · by_cases y : H i j = 0
    · exact x.trans y.symm
    exact test b g (fun w hw => (h w hw).symm) i j y
  exact (test g b h i j x).symm

/-- An arbitrary additive phase group suffices, including ZMod (q+1).
Only a list of accept/refuse decisions is observed. -/
theorem four_probes (size : 4 ≤ Fintype.card V) (g : Legal G) (b : Legal H) (ne : G ≠ H) :
    ∃ w : List (Request V A), w.length ≤ 4 ∧ receipts G w ≠ receipts H w := by
  by_contra fail
  exact ne (rigid size g b fun w hw => by
    by_contra v
    exact fail ⟨w, hw, v⟩)

theorem phase_records {n q : ℕ} (hn : 4 ≤ n) {S T : Table (Fin n) (ZMod (q+1))}
    (s : Legal S) (t : Legal T) (ne : S ≠ T) :
    ∃ w : List (Request (Fin n) (ZMod (q+1))),
      w.length ≤ 4 ∧ receipts S w ≠ receipts T w :=
  four_probes (by simpa using hn) s t ne

/-! ## A pair and a triangle

The only difference initially lies inside the isolated pair. Changing
the decision at an endpoint needs an internal request, an external
request to open a destination and a request crossing the cut. These
three preparations leave the decision itself for request four.
-/
section Sharp

omit [Fintype V] in
theorem extend {n : ℕ} (prev : Agree G H n)
    (same : ∀ x y, Allows G x y ↔ Allows H x y)
    (next : ∀ x y d, x ≠ y → Allows G x y → Agree (edit G x y d) (edit H x y d) n) :
    Agree G H (n+1) := by
  intro w hw
  cases w with
  | nil => rfl
  | cons t w =>
    have len : w.length ≤ n := by simpa using hw
    by_cases a : Allows G t.x t.y
    · simpa [receipts, a, (same _ _).mp a] using next _ _ t.d t.diff a w len
    · simpa [receipts, a, mt (same _ _).mpr a] using prev w len

omit [Fintype V] in
theorem first (same : ∀ x y, Allows G x y ↔ Allows H x y) : Agree G H 1 := by
  have nil : ∀ S T : Table V A, Agree S T 0 := by
    intro S T w hw
    cases w with
    | nil => rfl
    | cons => simp at hw
  exact extend (nil _ _) same fun _ _ _ _ _ => nil _ _

variable (P : V → Prop)

def PairSide := ∀ x y z, P x → P y → P z → x ≠ y → x ≠ z → y = z
def Common (G H : Table V A) := ∀ x y, ¬ (P x ∧ P y) → G x y = H x y
def Unchanged (G H : Table V A) := ∀ x y, P x → P y → (G x y = 0 ↔ H x y = 0)
def Cut (G : Table V A) := ∀ x y, P x → ¬ P y → G x y = 0
def Jam (G : Table V A) := ∀ x, ¬ P x → ¬ Room G x

omit [Fintype V] in
theorem common_edit (e : Common P G H) (x y : V) (d : A) :
    Common P (edit G x y d) (edit H x y d) := by
  intro a b h
  simp only [edit, e a b h]

omit [Fintype V] in
omit [DecidableEq V] in
theorem isolated (p : PairSide P) (g : Legal G) (b : Legal H)
    (e : Common P G H) (c : Cut P G) : ∀ x y, Allows G x y ↔ Allows H x y := by
  have rm {T : Table V A} (s : Legal T) (u : Cut P T) (x : V) (hx : P x) : Room T x := by
    intro y z f h
    apply p x y z hx _ _ (s.ne f) (s.ne h)
    · by_contra ny
      exact f (u x y hx ny)
    · by_contra nz
      exact h (u x z hx nz)
  have c' : Cut P H := fun x y hx ny => (e x y (fun a => ny a.2)).symm.trans (c x y hx ny)
  have room (x : V) : Room G x ↔ Room H x := by
    by_cases hx : P x
    · exact iff_of_true (rm g c _ hx) (rm b c' _ hx)
    have eq : G x = H x := funext fun y => e x y (fun a => hx a.1)
    exact ⟨same_room eq.symm, same_room eq⟩
  intro x y
  by_cases h : P x ∧ P y
  · exact iff_of_true (.inr ⟨rm g c _ h.1, rm g c _ h.2⟩)
      (.inr ⟨rm b c' _ h.1, rm b c' _ h.2⟩)
  simp only [Allows, e _ _ h, room]

omit [Fintype V] [DecidableEq V] in
theorem aligned (e : Common P G H) (u : Unchanged P G H) :
    ∀ x y, Allows G x y ↔ Allows H x y := by
  have a (x y : V) : G x y = 0 ↔ H x y = 0 := by
    by_cases h : P x ∧ P y
    · exact u x y h.1 h.2
    rw [e x y h]
  intro x y
  simp only [Allows, Room, ne_eq, a]

omit [Fintype V] in
theorem inside_edit (c : Cut P G) (hx : P i) (hy : P j) (d : A) :
    Cut P (edit G i j d) := by
  intro a b ha hb
  have ni : b ≠ i := fun h => hb (h.symm ▸ hx)
  have nj : b ≠ j := fun h => hb (h.symm ▸ hy)
  simp [edit, ni, nj, c a b ha hb]

omit [Fintype V] in
theorem other_edit (u : Unchanged P G H) (h : ¬(P i ∧ P j)) (d : A) :
    Unchanged P (edit G i j d) (edit H i j d) := by
  intro a b ha hb
  have ne : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h ⟨ha,hb⟩
    · exact h ⟨hb,ha⟩
  simp only [edit, ite_eq_right ne, u a b ha hb]

omit [Fintype V] [DecidableEq V] in
theorem no_cross (g : Legal G) (c : Cut P G) (s : Jam P G) (a : Allows G i j) :
    (P i ∧ P j) ∨ (¬ P i ∧ ¬ P j) := by
  by_cases hx : P i
  · by_cases hy : P j
    · exact .inl ⟨hx,hy⟩
    exact (a.elim (fun n => n (c _ _ hx hy)) (fun r => s _ hy r.2)).elim
  by_cases hy : P j
  · exact (a.elim (fun n => n ((g.sym i j).trans (c _ _ hy hx))) (fun r => s _ hx r.1)).elim
  exact .inr ⟨hx,hy⟩

omit [Fintype V] in
theorem delay_two (p : PairSide P) (g : Legal G) (b : Legal H)
    (e : Common P G H) (c : Cut P G) (h : Unchanged P G H ∨ Jam P G) :
    Agree G H 2 := by
  have base := isolated P p g b e c
  refine extend (first base) base ?_
  intro x y d xy a
  have nextCut (c' : Cut P (edit G x y d)) : Agree (edit G x y d) (edit H x y d) 1 :=
    first (isolated P p (g.after xy a _) (b.after xy ((base x y).mp a) _)
      (common_edit P e x y d) c')
  by_cases both : P x ∧ P y
  · exact nextCut (inside_edit P c both.1 both.2 d)
  rcases h with u | s
  · exact first (aligned P (common_edit P e x y d) (other_edit P u both d))
  have z := (no_cross P g c s a).resolve_left both
  apply nextCut
  intro i j hi hj
  rw [away (i:=i) (x:=x) (y:=y) G d (fun eq => z.1 (eq ▸ hi)) (fun eq => z.2 (eq ▸ hi))]
  exact c i j hi hj

omit [Fintype V] in
theorem delay_three (p : PairSide P) (g : Legal G) (b : Legal H)
    (e : Common P G H) (c : Cut P G) (u : Unchanged P G H) (s : Jam P G) :
    Agree G H 3 := by
  have base := isolated P p g b e c
  refine extend (delay_two P p g b e c (.inl u)) base ?_
  intro x y d xy a
  apply delay_two P p (g.after xy a _) (b.after xy ((base x y).mp a) _)
    (common_edit P e x y d)
  · rcases no_cross P g c s a with inP | out
    · exact inside_edit P c inP.1 inP.2 d
    intro i j hi hj
    rw [away (i:=i) (x:=x) (y:=y) G d (fun eq => out.1 (eq ▸ hi)) (fun eq => out.2 (eq ▸ hi))]
    exact c i j hi hj
  · by_cases both : P x ∧ P y
    · right
      intro i hi r
      apply s _ hi
      exact same_room (away (i:=i) (x:=x) (y:=y) G d (fun eq => hi (eq.symm ▸ both.1))
        (fun eq => hi (eq.symm ▸ both.2))).symm r
    exact .inl (other_edit P u both d)

end Sharp

def inside (x : Fin 5) : Prop := x.val < 2

def exampleGraph (d : ZMod 3) : Table (Fin 5) (ZMod 3) := fun x y =>
  if x = y then 0 else if x.val < 2 then (if y.val < 2 then d else 0)
  else if y.val < 2 then 0 else 1

set_option maxHeartbeats 1000000 in
theorem example_legal (d : ZMod 3) : Legal (exampleGraph d) := by
  have e : ∀ x y, exampleGraph d x y ≠ 0 → exampleGraph 1 x y ≠ 0 := by
    intro x y
    unfold exampleGraph
    split_ifs <;> simp
  constructor
  · intro x y
    unfold exampleGraph
    by_cases h : x = y
    · rw [h]
    split_ifs <;> simp_all
  · intro x
    simp [exampleGraph]
  · have t : ∀ i j k l, exampleGraph 1 i j ≠ 0 → exampleGraph 1 i k ≠ 0 →
        exampleGraph 1 i l ≠ 0 → j = k ∨ j = l ∨ k = l := by decide
    exact fun i j k l a b c => t i j k l (e _ _ a) (e _ _ b) (e _ _ c)

theorem sharp :
    ∃ S T : Table (Fin 5) (ZMod 3), Legal S ∧ Legal T ∧ S ≠ T ∧ Agree S T 3 := by
  refine ⟨exampleGraph 1, exampleGraph 2, example_legal _, example_legal _, ?_, ?_⟩
  · intro h
    exact (by decide : exampleGraph 1 0 1 ≠ exampleGraph 2 0 1)
      (congrFun (congrFun h 0) 1)
  · apply delay_three inside _ (example_legal _) (example_legal _)
    · unfold Common inside
      decide
    · unfold Cut inside
      decide
    · unfold Unchanged inside
      decide
    · unfold Jam Room inside
      decide
    · unfold PairSide inside
      decide

/-! ## Exact readable records

The two output sectors of a request correspond to acceptance and refusal.
An isometry into their orthogonal sum preserves the sum of the two branch
overlaps. The actual updated state need only represent the correct graph.
It may depend on the whole past. This argument needs a readable receipt,
or a physical test producing such sectors. It does not construct that test
for a coherent gate lacking a receipt.
-/

section Memory

variable {M K : Type} [Zero M] [AddZeroClass K]

/-- Abstract overlap formulation, applicable to unnormalized pure states.
For complex vectors, B can be the inner product. -/
structure Readable (B : M → M → K) (post : Request V A → M → Bool → M)
    (rep : Table V A → M → Prop) : Prop where
  left : ∀ y, B 0 y = 0
  right : ∀ x, B x 0 = 0
  preserve : ∀ t x y, B x y =
    B (post t x true) (post t y true) + B (post t x false) (post t y false)
  accept : ∀ {G x}, rep G x → ∀ t : Request V A, Allows G t.x t.y →
    post t x false = 0 ∧ rep (edit G t.x t.y t.d) (post t x true)
  refuse : ∀ {G x}, rep G x → ∀ t : Request V A, ¬ Allows G t.x t.y →
    post t x true = 0 ∧ rep G (post t x false)

variable {B : M → M → K} {post : Request V A → M → Bool → M}
  {rep : Table V A → M → Prop} {x y : M}

omit [Fintype V] in
theorem Readable.equal_trace (r : Readable B post rep)
    (u : rep G x) (v : rep H y) (ne : B x y ≠ 0)
    (w : List (Request V A)) : receipts G w = receipts H w := by
  induction w generalizing G H x y with
  | nil => rfl
  | cons t w ih =>
    rw [r.preserve t] at ne
    by_cases a : Allows G t.x t.y
    · obtain ⟨z,u'⟩ := r.accept u t a
      rw [z, r.left, add_zero] at ne
      by_cases b : Allows H t.x t.y
      · have e := ih u' (r.accept v t b).2 ne
        simp [receipts, a, b, e]
      · exact (ne (by rw [(r.refuse v t b).1, r.right])).elim
    · obtain ⟨z,u'⟩ := r.refuse u t a
      rw [z, r.left, zero_add] at ne
      by_cases b : Allows H t.x t.y
      · exact (ne (by rw [(r.accept v t b).1, r.right])).elim
      · have e := ih u' (r.refuse v t b).2 ne
        simp [receipts, a, b, e]

/-- Distinct legal phase records require orthogonal memories in any
implementation with exact receipt sectors and overlap preservation. -/
theorem orthogonal (size : 4 ≤ Fintype.card V) (g : Legal G) (b : Legal H) (diff : G ≠ H)
    (r : Readable B post rep) (u : rep G x) (v : rep H y) : B x y = 0 := by
  by_contra ne
  obtain ⟨w, _, sep⟩ := four_probes size g b diff
  exact sep (r.equal_trace u v ne w)

end Memory
/-! An inhabited instance on orthogonal basis labels, with an extra
symbol for the zero vector. This checks the interface on these states
and does not require the labels to constitute an entire vector space. -/
section Basis

abbrev Label (V A : Type) := Option (Table V A)

omit [Fintype V] in
local instance : Zero (Label V A) := ⟨none⟩

open scoped Classical in
noncomputable def gram : Label V A → Label V A → ℕ
  | some G, some H => if G = H then 1 else 0
  | _, _ => 0

open scoped Classical in
noncomputable def output (t : Request V A) : Label V A → Bool → Label V A
  | none, _ => none
  | some G, b =>
    if Allows G t.x t.y then if b then some (edit G t.x t.y t.d) else none
    else if b then none else some G

omit [Fintype V] in
theorem edit_inj (x y : V) (d : A) : edit G x y d = edit H x y d ↔ G = H := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  funext i j
  have w := congrFun (congrFun e i) j
  unfold edit at w
  split at w
  · exact add_right_cancel w
  · exact w

theorem basis_readable :
    Readable (gram (V := V) (A := A)) output (fun G x => x = some G) := by
  constructor
  · intro y
    cases y <;> rfl
  · intro x
    cases x <;> rfl
  · intro t x y
    cases x with
    | none => cases y <;> simp [output, gram]
    | some G =>
      cases y with
      | none => simp [output, gram]
      | some H =>
        by_cases a : Allows G t.x t.y <;> by_cases b : Allows H t.x t.y
        · by_cases e : G = H
          · subst H; simp [output, a, gram]
          have neq := mt (edit_inj t.x t.y t.d).mp e
          simp [output, a, b, gram, e, neq]
        · have ne : G ≠ H := fun e => b (e ▸ a)
          simp [output, a, b, gram, ne]
        · have ne : G ≠ H := fun e => a (e.symm ▸ b)
          simp [output, a, b, gram, ne]
        · simp [output, a, b, gram]
  · rintro G _ rfl t h
    simp [output, h]
    rfl
  · rintro G _ rfl t h
    simp [output, h]
    rfl

end Basis
end PhaseProbe
