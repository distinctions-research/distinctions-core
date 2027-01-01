module

public import Std

@[expose] public section

/-!
# Which prior encounters can be ordered from one present cut?

For The Order of Two Repairs, DCCCLXXXII–III. This file proves the
criterion for any finite strict partial order. The special case at the
end uses failure ranks in increasing order and success ranks in decreasing
order. The allowed histories are single-cell toggles through ideals.
Lists are read backward in physical time, so a first discovery names
the last forward encounter. The construction does not fix an initial
configuration. It works even when only a subset of cells is queried.
-/

namespace Toggle

structure Order (A : Type) where
  lt : A → A → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  cells : List A
  complete : ∀ x, x ∈ cells

variable {A : Type}
abbrev Cut (A : Type) := A → Bool
variable (o : Order A)

/-- A colored cell requires all earlier cells to be colored. -/
def Ideal (s : Cut A) : Prop :=
  ∀ x y, o.lt x y → s y = true → s x = true

/-- In reverse time, y must be touched before x when this holds. -/
def Blocks (s : Cut A) (x y : A) : Prop :=
  (s x = true ∧ s y = true ∧ o.lt x y) ∨
  (s x = false ∧ s y = false ∧ o.lt y x)

def Compatible (s : Cut A) (xs : List A) :=
  xs.Pairwise fun x y => ¬ Blocks o s x y

variable {o} {s : Cut A} {x y z : A}

theorem not_self (o : Order A) (s : Cut A) (x : A) : ¬ Blocks o s x x := by
  rintro (⟨_,_,h⟩|⟨_,_,h⟩) <;> exact o.irrefl x h

theorem apart (h : Blocks o s x y) : x ≠ y := by
  intro e
  subst y
  exact not_self o s x h

theorem blocks_trans (h : Blocks o s x y) (k : Blocks o s y z) : Blocks o s x z := by
  rcases h with ⟨a,b,h⟩|⟨a,b,h⟩ <;> rcases k with ⟨c,d,k⟩|⟨c,d,k⟩
  · exact .inl ⟨a,d,o.trans h k⟩
  · simp [b] at c
  · simp [b] at c
  · exact .inr ⟨a,d,o.trans k h⟩

/-- Walk up the strict blocker order until no listed cell blocks the result. -/
theorem extend (o : Order A) (s : Cut A) (c : List A) (x : A) :
    ∃ y, (x = y ∨ Blocks o s x y) ∧ ∀ z ∈ c, ¬ Blocks o s y z := by
  induction c with
  | nil => exact ⟨x,.inl rfl,by simp⟩
  | cons v c ih =>
    obtain ⟨y,p,h⟩ := ih
    by_cases e : Blocks o s y v
    · refine ⟨v,.inr ?_,?_⟩
      · rcases p with rfl|p
        · exact e
        · exact blocks_trans p e
      · intro z hz a
        rcases List.mem_cons.mp hz with rfl|w
        · exact not_self _ _ _ a
        · exact h z w (blocks_trans e a)
    · refine ⟨y,p,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|w
      · exact e
      · exact h z w

variable [DecidableEq A]

def flip (s : Cut A) (x : A) : Cut A := fun y => if y = x then !s y else s y

theorem flip_self (s : Cut A) (x : A) : flip s x x = !s x := by simp [flip]
theorem flip_else (s : Cut A) (ne : y ≠ x) : flip s x y = s y := by simp [flip,ne]

theorem invert (s : Cut A) (x : A) : flip (flip s x) x = s := by
  funext y
  by_cases eq : y = x
  · subst y; simp [flip_self]
  · rw [flip_else _ eq, flip_else _ eq]

theorem obstructs (h : Ideal o (flip s x)) (b : Blocks o s x y) : False := by
  have e := Ne.symm (apart b)
  rcases b with ⟨u,v,l⟩|⟨u,v,l⟩
  · have p := h _ _ l (by rw [flip_else _ e,v])
    simp [flip_self,u] at p
  · have p := h _ _ l (by simp [flip_self,u])
    simp [flip_else _ e,v] at p

theorem available (h : Ideal o s) (u : ∀ y, ¬ Blocks o s x y) : Ideal o (flip s x) := by
  intro a b e hb
  have ne : a ≠ b := by intro eq; subst b; exact o.irrefl a e
  by_cases ea : a = x
  · subst a
    rw [flip_else _ (Ne.symm ne)] at hb
    exact False.elim (u b (.inl ⟨h _ _ e hb,hb,e⟩))
  rw [flip_else _ ea]
  by_cases eb : b = x
  · subst b
    have z : s x = false := by simpa [flip] using hb
    cases k : s a with
    | true => rfl
    | false => exact False.elim (u a (.inr ⟨z,k,e⟩))
  exact h _ _ e (by rw [flip_else _ eb] at hb; exact hb)

theorem shrinks (b : Blocks o s x y) (h : Blocks o (flip s y) x z) :
    z ≠ y ∧ Blocks o s x z := by
  have ne := apart b
  have d : z ≠ y := by
    intro e
    subst z
    unfold Blocks at h
    rw [flip_else _ ne,flip_self] at h
    rcases b with ⟨a,k,_⟩|⟨a,k,_⟩ <;> simp [a,k] at h
  exact ⟨d,by simpa only [Blocks,flip_else _ ne,flip_else _ d] using h⟩

theorem unchanged {xs : List A} (e : x ∉ xs) :
    Compatible o (flip s x) xs ↔ Compatible o s xs := by
  unfold Compatible
  constructor <;> intro h <;> apply List.Pairwise.imp_of_mem _ h <;>
    intro a b ha hb <;>
    have ea : a ≠ x := fun u => e (u ▸ ha) <;>
    have eb : b ≠ x := fun u => e (u ▸ hb) <;>
    simp only [Blocks,flip_else _ ea,flip_else _ eb,imp_self]

/-- Between discoveries, toggles of previously seen or unqueried cells
may be necessary. A remaining requested cell cannot be skipped. -/
inductive Reads : List A → List A → Prop where
  | done {w} : Reads [] w
  | next {x xs w} : Reads xs w → Reads (x::xs) (x::w)
  | skip {x xs w} : x ∉ xs → Reads xs w → Reads xs (x::w)

inductive Path (o : Order A) : Cut A → List A → Prop where
  | stop (s : Cut A) : Ideal o s → Path o s []
  | step (s : Cut A) (x : A) {w : List A} : Ideal o s → Path o (flip s x) w → Path o s (x::w)

theorem start {w} (h : Path o s w) : Ideal o s := by
  cases h with
  | stop _ e => exact e
  | step _ _ e _ => exact e


theorem necessary {xs w} (h : Path o s w) (r : Reads xs w) (nd : xs.Nodup) :
    Compatible o s xs := by
  induction r generalizing s with
  | done => exact .nil
  | @next x xs w _ ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    cases h with
    | step _ _ _ k =>
      exact .cons (fun _ _ b => obstructs (start k) b) ((unchanged ne).mp (ih k nd))
  | skip ne _ ih =>
    cases h with
    | step _ _ _ k => exact (unchanged ne).mp (ih k nd)

omit [DecidableEq A] in
theorem maximal_blocker (b : Blocks o s x y) :
    ∃ z, Blocks o s x z ∧ ∀ v, ¬ Blocks o s z v := by
  obtain ⟨z,p,k⟩ := extend o s o.cells y
  refine ⟨z,?_,fun v => k v (o.complete v)⟩
  rcases p with rfl|p
  · exact b
  · exact blocks_trans b p

/-- The first discovery of the next requested x can always be achieved
in at most one step plus the number of candidate blockers. -/
theorem expose {xs : List A} (ne : x ∉ xs) (limit : Nat)
    (rest : ∀ u, Ideal o u → Compatible o u xs →
      ∃ w, Path o u w ∧ Reads xs w ∧ w.length ≤ limit)
    (c : List A) (cover : ∀ y, Blocks o s x y → y ∈ c)
    (h : Ideal o s) (ok : Compatible o s (x :: xs)) :
    ∃ w, Path o s w ∧ Reads (x :: xs) w ∧ w.length ≤ limit + c.length + 1 := by
  generalize size : c.length = n
  induction n using Nat.strongRecOn generalizing s c with
  | ind n ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ok
    by_cases b : ∃ y, Blocks o s x y
    · obtain ⟨y,by'⟩ := b
      obtain ⟨z,d,mx⟩ := maximal_blocker by'
      have away : z ∉ x :: xs := by
        intro hz
        rcases List.mem_cons.mp hz with a|a
        · exact apart d a.symm
        · exact first z a d
      have less := List.length_erase_of_mem (cover z d)
      have pos := List.length_pos_of_mem (cover z d)
      have cov : ∀ v, Blocks o (flip s z) x v → v ∈ c.erase z := by
        intro v hv
        obtain ⟨neq,bv⟩ := shrinks d hv
        exact (List.mem_erase_of_ne neq).mpr (cover _ bv)
      obtain ⟨w,p,r,e⟩ := ih (c.erase z).length (by omega) _ cov (available h mx)
        ((unchanged away).mpr ok) rfl
      exact ⟨z::w,.step _ _ h p,.skip away r,by simp only [List.length_cons]; omega⟩
    · have c' := available h (fun y k => b ⟨y,k⟩)
      obtain ⟨w,p,r,e⟩ := rest _ c' ((unchanged ne).mpr tail)
      exact ⟨x::w,.step _ _ h p,.next r,by simp only [List.length_cons]; omega⟩

theorem realize {xs : List A} (h : Ideal o s) (nd : xs.Nodup) (ok : Compatible o s xs) :
    ∃ w, Path o s w ∧ Reads xs w ∧ w.length ≤ xs.length * (o.cells.length+1) := by
  induction xs generalizing s with
  | nil => exact ⟨[],.stop _ h,.done,by simp⟩
  | cons x xs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    exact expose ne _ (fun _ a c => ih a d c) o.cells (fun y _ => o.complete y) h ok

theorem exact_order {xs : List A} (h : Ideal o s) (nd : xs.Nodup) :
    (∃ w, Path o s w ∧ Reads xs w) ↔ Compatible o s xs := by
  constructor
  · rintro ⟨w,p,r⟩; exact necessary p r nd
  · intro ok
    obtain ⟨w,p,r,_⟩ := realize h nd ok
    exact ⟨w,p,r⟩

/-! ## Same start, same finish and same number of crossings of every pair

A legal reverse scan can always retrace itself. To compare two scans,
concatenate their closed excursions in either order. Each block restores
the whole payload. Both orders therefore have exactly the same multiset
of crossing labels and the same initial and final material. This uses
only edge inversion. Operations sharing a participant need not commute.
-/

omit [DecidableEq A] in
theorem Reads.suffix {xs w} (h : Reads xs w) (v : List A) : Reads xs (w ++ v) := by
  induction h with
  | done => exact .done
  | next _ ih => exact .next ih
  | skip e _ ih => exact .skip e ih

def loop (w : List A) := w ++ w.reverse

theorem retrace {w u} (p : Path o s w) (k : Path o s u) : Path o s (loop w ++ u) := by
  induction p generalizing u with
  | stop => exact k
  | step q i h tail ih =>
    have back : Path o (flip q i) (i::u) := .step _ _ (start tail) (by rw [invert]; exact k)
    simpa [loop,List.append_assoc] using Path.step q i h (ih back)

variable {B : Type}
abbrev Gate (A B : Type) := Cut A → A → B → B

def Reversible (o : Order A) (g : Gate A B) : Prop :=
  ∀ s i, Ideal o s → Ideal o (flip s i) → ∀ b, g (flip s i) i (g s i b) = b

def run (g : Gate A B) (s : Cut A) (b : B) : List A → Cut A × B
  | [] => (s,b)
  | i::w => run g (flip s i) (g s i b) w

theorem retrace_payload {g : Gate A B} (rev : Reversible o g) {w}
    (p : Path o s w) (b : B) (u : List A) :
    run g s b (loop w ++ u) = run g s b u := by
  induction p generalizing b u with
  | stop => rfl
  | step q i h tail ih =>
    rw [show ∀ w : List A, loop (i::w) ++ u = i :: (loop w ++ i::u) from
        by intro w; simp [loop,List.append_assoc]]
    rw [run, ih,run,rev _ _ h (start tail),invert]

/-- The list is a backward history. The same reversible rule reconstructs
the starting material from the present, one edge at a time. -/
structure Returns (o : Order A) (g : Gate A B) (s : Cut A) (xs w : List A) : Prop where
  legal : Path o s w
  order : Reads xs w
  restores_payload : ∀ b, run g s b w = (s,b)

theorem paired_orders {g : Gate A B} (rev : Reversible o g) (h : Ideal o s)
    {xs ys : List A} (dx : xs.Nodup) (dy : ys.Nodup)
    (cx : Compatible o s xs) (cy : Compatible o s ys) :
    ∃ w u, Returns o g s xs w ∧ Returns o g s ys u ∧ w.Perm u ∧
      w.length ≤ 2 * (xs.length + ys.length) * (o.cells.length + 1) := by
  obtain ⟨a,pa,ra,ba⟩ := realize h dx cx
  obtain ⟨b,pb,rb,bb⟩ := realize h dy cy
  have stops := Path.stop s h
  have al : Path o s (loop a) := by simpa using retrace pa stops
  have bl : Path o s (loop b) := by simpa using retrace pb stops
  have endA (v : B) : run g s v (loop a) = (s,v) := by
    simpa [run] using retrace_payload rev pa v []
  have endB (v : B) : run g s v (loop b) = (s,v) := by
    simpa [run] using retrace_payload rev pb v []
  refine ⟨loop a ++ loop b,loop b ++ loop a,?_,?_,List.perm_append_comm,?_⟩
  · exact ⟨retrace pa bl,(ra.suffix _).suffix _,
      fun v => (retrace_payload rev pa v _).trans (endB v)⟩
  · exact ⟨retrace pb al,(rb.suffix _).suffix _,
      fun v => (retrace_payload rev pb v _).trans (endA v)⟩
  · simp only [loop,List.length_append,List.length_reverse]
    rw [Nat.mul_assoc 2,Nat.add_mul]
    omega

/-- Two queried cells can be discovered in either order exactly when
neither blocks the other. Both histories can have the same duration
and the very same input and output for every reversible payload. -/
theorem ambiguous_iff {g : Gate A B} (rev : Reversible o g) (h : Ideal o s) (ne : x ≠ y) :
    (∃ w u, Returns o g s [x,y] w ∧ Returns o g s [y,x] u ∧ w.Perm u) ↔
      ¬ Blocks o s x y ∧ ¬ Blocks o s y x := by
  have dx : [x,y].Nodup := by simp [ne]
  have dy : [y,x].Nodup := by simp [ne.symm]
  constructor
  · rintro ⟨w,u,a,b,_⟩
    have xx := necessary a.legal a.order dx
    have yy := necessary b.legal b.order dy
    simpa [Compatible] using And.intro xx yy
  · rintro ⟨a,b⟩
    obtain ⟨w,u,p,q,r,_⟩ := paired_orders rev h dx dy
      (by simp [Compatible,a]) (by simp [Compatible,b])
    exact ⟨w,u,p,q,r⟩


/-- A concatenation of closed excursions. We leave the oldest events
free so that every cell, even one outside the query, can be visited. -/
inductive Closed (o : Order A) (s : Cut A) : List A → Prop where
  | nil : Closed o s []
  | cons {w u} : Path o s w → Closed o s u → Closed o s (loop w ++ u)

theorem prepend_path {w u} (p : Closed o s w) (k : Path o s u) : Path o s (w++u) := by
  induction p with
  | nil => exact k
  | cons p _ ih => rw [List.append_assoc]; exact retrace p ih

theorem prefix_run {g : Gate A B} (rev : Reversible o g) {w}
    (p : Closed o s w) (b : B) (u : List A) :
    run g s b (w ++ u) = run g s b u := by
  induction p with
  | nil => rfl
  | cons p _ ih => rw [List.append_assoc, retrace_payload rev p]; exact ih

omit [DecidableEq A] in
theorem reads_occurs {xs w : List A} (r : Reads xs w) : ∀ x ∈ xs, x ∈ w := by
  induction r with
  | done => simp
  | next _ ih =>
    intro x e
    rcases List.mem_cons.mp e with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih x h)
  | skip _ _ ih => exact fun x e => List.mem_cons_of_mem _ (ih x e)

theorem cover (h : Ideal o s) (xs : List A) : ∃ w, Closed o s w ∧ ∀ a ∈ xs, a ∈ w := by
  induction xs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons x xs ih =>
    obtain ⟨w,p,k⟩ := ih
    obtain ⟨u,q,r,_⟩ := realize (xs := [x]) h (by simp) (by simp [Compatible])
    refine ⟨_,.cons q p,?_⟩
    intro a e
    rcases List.mem_cons.mp e with rfl|a'
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (reads_occurs r _ List.mem_cons_self))))
    · exact List.mem_append.mpr (.inr (k a a'))

/-- All prior encounters can be guaranteed simultaneously. Two
compatible discovery orders can differ even with the same start, end,
number of steps, and number of contacts of each particular rank pair. -/
theorem complete_pair {g : Gate A B} (rev : Reversible o g) (h : Ideal o s)
    {xs ys : List A} (dx : xs.Nodup) (dy : ys.Nodup)
    (cx : Compatible o s xs) (cy : Compatible o s ys) :
    ∃ w u, Returns o g s xs w ∧ Returns o g s ys u ∧ w.Perm u ∧
      ∀ a, a ∈ w ∧ a ∈ u := by
  obtain ⟨a,pa,ra,_⟩ := realize h dx cx
  obtain ⟨b,pb,rb,_⟩ := realize h dy cy
  obtain ⟨v,pv,hv⟩ := cover h o.cells
  have ev : Path o s v := by simpa using prepend_path pv (.stop _ h)
  have left : Closed o s (loop a ++ (loop b ++ v)) := .cons pa (.cons pb pv)
  have right : Closed o s (loop b ++ (loop a ++ v)) := .cons pb (.cons pa pv)
  refine ⟨_,_,⟨retrace pa (retrace pb ev),(ra.suffix _).suffix _,?_⟩,
    ⟨retrace pb (retrace pa ev),(rb.suffix _).suffix _,?_⟩,?_,?_⟩
  · intro x
    simpa [run] using prefix_run rev left x []
  · intro x
    simpa [run] using prefix_run rev right x []
  · rw [← List.append_assoc,← List.append_assoc (loop b)]
    exact List.Perm.append_right v List.perm_append_comm
  · intro x
    have := hv x (o.complete x)
    simp [this]

/-! ## Physical interpretation of the rectangular order

Participants are named only in the proof. Their within-kind order is
fixed. A comparison between different kinds is stored by the cut.
Transitivity exactly recovers the ideal constraint, and legal toggles
are precisely adjacent opposite-kind trades.
-/

abbrev Cell (n m : Nat) := Fin n × Fin m
abbrev Participant (n m : Nat) := Sum (Fin n) (Fin m)

def grid (n m : Nat) : Order (Cell n m) where
  lt x y := x.1.val ≤ y.1.val ∧ y.2.val ≤ x.2.val ∧
    (x.1.val < y.1.val ∨ y.2.val < x.2.val)
  irrefl _ := by omega
  trans := by intro x y z h k; omega
  cells := (List.finRange n).flatMap fun i => (List.finRange m).map (fun j => (i,j))
  complete c := by
    obtain ⟨i,j⟩ := c
    have e {r} (a : Fin r) : a ∈ List.finRange r := by
      rw [List.mem_iff_get]
      refine ⟨⟨a.val,by simp⟩,?_⟩
      apply Fin.ext
      rw [List.get_eq_getElem,List.getElem_finRange]
      rfl
    simp [e]

variable {n m : Nat}

def before (s : Cut (Cell n m)) : Participant n m → Participant n m → Prop
  | .inl i, .inl k => i.val < k.val
  | .inr j, .inr l => j.val < l.val
  | .inl i, .inr j => s (i,j) = true
  | .inr j, .inl i => s (i,j) = false

variable {q : Cut (Cell n m)}

theorem before_irrefl (q : Cut (Cell n m)) (a : Participant n m) : ¬ before q a a := by
  cases a <;> simp [before]

theorem before_total (q : Cut (Cell n m)) (a b : Participant n m) (ne : a ≠ b) :
    before q a b ∨ before q b a := by
  cases a <;> cases b <;> simp [before] at * <;> omega

theorem lower_rank (h : Ideal (grid n m) q) {i k : Fin n} {j l : Fin m}
    (a : i.val ≤ k.val) (b : l.val ≤ j.val) (hk : q (k,l) = true) : q (i,j) = true := by
  by_cases e : i = k ∧ j = l
  · rw [e.1,e.2]; exact hk
  apply h _ _ _ hk
  simp only [grid]
  omega

theorem cut_transitive (h : Ideal (grid n m) q) :
    ∀ a b c, before q a b → before q b c → before q a c := by
  intro u v w
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      cases w with
      | inl t => simp only [before]; omega
      | inr j =>
        intro a b
        exact lower_rank h (Nat.le_of_lt a) (Nat.le_refl _) b
    | inr j =>
      cases w with
      | inl k =>
        simp only [before]
        intro a b
        by_cases y : i.val < k.val
        · exact y
        have e := lower_rank h (show k.val ≤ i.val by omega) (Nat.le_refl _) a
        simp [e] at b
      | inr l =>
        intro a b
        exact lower_rank h (Nat.le_refl _) (Nat.le_of_lt b) a
  | inr j =>
    cases v with
    | inl i =>
      cases w with
      | inl k =>
        simp only [before]
        intro a b
        cases e : q (k,j) with
        | false => rfl
        | true =>
          have u := lower_rank h (Nat.le_of_lt b) (Nat.le_refl _) e
          simp [u] at a
      | inr l =>
        simp only [before]
        intro a b
        by_cases y : j.val < l.val
        · exact y
        have e := lower_rank h (Nat.le_refl _) (show l.val ≤ j.val by omega) b
        simp [e] at a
    | inr l =>
      cases w with
      | inl k =>
        simp only [before]
        intro a b
        cases e : q (k,j) with
        | false => rfl
        | true =>
          have u := lower_rank h (Nat.le_refl _) (Nat.le_of_lt a) e
          simp [u] at b
      | inr t => simp only [before]; omega

theorem order_characterization :
    Ideal (grid n m) q ↔ ∀ a b c, before q a b → before q b c → before q a c := by
  refine ⟨cut_transitive,?_⟩
  rintro f ⟨i,j⟩ ⟨k,l⟩ e y
  simp only [grid] at e
  have h : q (i,l) = true := by
    by_cases a : i = k
    · subst k; exact y
    · exact f (.inl i) (.inl k) (.inr l) (by simp only [before]; omega) y
  by_cases b : j = l
  · subst l; exact h
  · exact f (.inl i) (.inr l) (.inr j) h (by simp only [before]; omega)

def Adjacent (q : Cut (Cell n m)) (i : Fin n) (j : Fin m) : Prop :=
  ∀ v, ¬ (before q (.inl i) v ∧ before q v (.inr j)) ∧
       ¬ (before q (.inr j) v ∧ before q v (.inl i))

theorem adjacent_iff (h : Ideal (grid n m) q) (i : Fin n) (j : Fin m) :
    Adjacent q i j ↔ Ideal (grid n m) (flip q (i,j)) := by
  constructor
  · intro adj
    apply available h
    rintro ⟨k,l⟩ (⟨a,b,e⟩|⟨a,b,e⟩)
    · simp only [grid] at e
      rcases e.2.2 with d|d
      · exact (adj (.inl k)).1 ⟨d,lower_rank h (Nat.le_refl _) e.2.1 b⟩
      · exact (adj (.inr l)).1 ⟨lower_rank h e.1 (Nat.le_refl _) b,d⟩
    · simp only [grid] at e
      rcases e.2.2 with d|d
      · have c : q (k,j) = false := by
          cases u : q (k,j) with
          | false => rfl
          | true =>
            have z := lower_rank h (Nat.le_refl _) e.2.1 u
            simp [z] at b
        exact (adj (.inl k)).2 ⟨c,d⟩
      · have c : q (i,l) = false := by
          cases u : q (i,l) with
          | false => rfl
          | true =>
            have z := lower_rank h e.1 (Nat.le_refl _) u
            simp [z] at b
        exact (adj (.inr l)).2 ⟨d,c⟩
  · intro h' v
    constructor
    · rintro ⟨a,b⟩
      have z : q (i,j) = true := cut_transitive h _ _ _ a b
      cases v with
      | inl k => exact obstructs h' (y := (k,j)) (.inl ⟨z,b, Nat.le_of_lt a, Nat.le_refl _, .inl a⟩)
      | inr l => exact obstructs h' (y := (i,l)) (.inl ⟨z,a, Nat.le_refl _, Nat.le_of_lt b, .inr b⟩)
    · rintro ⟨a,b⟩
      have z : q (i,j) = false := cut_transitive h _ _ _ a b
      cases v with
      | inl k => exact obstructs h' (y := (k,j)) (.inr ⟨z,a,Nat.le_of_lt b,Nat.le_refl _,.inl b⟩)
      | inr l => exact obstructs h' (y := (i,l)) (.inr ⟨z,b,Nat.le_refl _, Nat.le_of_lt a,.inr a⟩)

end Toggle
