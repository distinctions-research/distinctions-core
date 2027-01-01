module

public import Std

@[expose] public section

namespace Distinctions.Observer.Places
variable {A B E H C : Type}

structure Roster (A : Type) where
  rows : List A
  unique : rows.Nodup
  all : ∀ a, a ∈ rows

def total (xs : List A) (f : A → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::ys => f x + total ys f

theorem split (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [total, total, total, ih]; omega

theorem ticks (xs : List A) (p : A → Bool) :
    total xs (fun x => if p x then 1 else 0) = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [total, List.countP_cons, ih, Nat.add_comm]

theorem transpose (xs : List A) (ys : List B) (r : A → B → Bool) :
    total xs (fun x => ys.countP (r x)) =
    total ys (fun y => xs.countP (fun x => r x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [total, total, List.countP_nil, Nat.zero_add]; exact ih
  | cons x xs ih =>
    rw [total, ih]
    simp only [List.countP_cons]
    rw [split, ticks, Nat.add_comm]

theorem upper (xs : List A) (f : A → Nat) (bound : ∀ x ∈ xs, f x ≤ 2) :
    total xs f ≤ 2*xs.length ∧ (total xs f = 2*xs.length → ∀ x ∈ xs, f x = 2) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun y h => bound y (by simp [h]))
    have c := bound x (by simp)
    rw [total, List.length_cons]
    constructor
    · omega
    · intro e y hy
      rcases List.mem_cons.mp hy with rfl|k
      · omega
      · exact b (by omega) y k

theorem lower (xs : List A) (f : A → Nat) (bound : ∀ x ∈ xs, 2 ≤ f x) :
    2*xs.length ≤ total xs f ∧ (total xs f = 2*xs.length → ∀ x ∈ xs, f x = 2) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun y h => bound y (by simp [h]))
    have c := bound x (by simp)
    rw [total, List.length_cons]
    constructor
    · omega
    · intro e y hy
      rcases List.mem_cons.mp hy with rfl|k
      · omega
      · exact b (by omega) y k

def deg [DecidableEq A] (es : Roster E) (L : E → A) (a : A) :=
  es.rows.countP (fun e => decide (L e = a))

theorem oneHit [DecidableEq A] (xs : List A) (nd : xs.Nodup) (x : A) (h : x ∈ xs) :
    xs.countP (fun a => decide (x=a)) = 1 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nd
    rw [List.countP_cons]
    by_cases hx : x=a
    · subst x
      have t : xs.countP (fun b => decide (a=b)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro b hb e
        have k := of_decide_eq_true e
        exact ha (k.symm ▸ hb)
      simp [t]
    · simp [hx, ih nd ((List.mem_cons.mp h).resolve_left hx)]

theorem count_eq [DecidableEq A] (es : Roster E) (as' : Roster A) (L : E → A) :
    total as'.rows (deg es L) = es.rows.length := by
  unfold deg
  rw [transpose as'.rows es.rows (fun a e => decide (L e = a))]
  have k : ∀ e, as'.rows.countP (fun a => decide (L e = a)) = 1 :=
    fun e => oneHit as'.rows as'.unique _ (as'.all _)
  simp only [k]
  generalize es.rows = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [total, ih, List.length_cons, Nat.add_comm]

variable [DecidableEq H] [DecidableEq C]

theorem saturation (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (current : E → C)
    (cap : ∀ x, deg es host x ≤ 2) (need : ∀ y, 2 ≤ deg es current y)
    (many : hs.rows.length ≤ cs.rows.length) :
    hs.rows.length = cs.rows.length ∧ es.rows.length = 2*hs.rows.length ∧
    (∀ x, deg es host x = 2) ∧ (∀ y, deg es current y = 2) := by
  obtain ⟨a,b⟩ := upper hs.rows (deg es host) (fun x _ => cap x)
  obtain ⟨c,d⟩ := lower cs.rows (deg es current) (fun y _ => need y)
  rw [count_eq es hs] at a b
  rw [count_eq es cs] at c d
  exact ⟨by omega, by omega, fun x => b (by omega) x (hs.all x),
      fun y => d (by omega) y (cs.all y)⟩


/-- A side of the incidence graph. Each pair with the same label is transposed. -/
structure Matching (L : E → A) where
  move : E → E
  free : ∀ x, move x ≠ x
  inv : ∀ x, move (move x) = x
  fiber : ∀ x y, L y = L x ↔ y=x ∨ y=move x

theorem pairOfLength (xs : List E) (nd : xs.Nodup) (len : xs.length = 2) :
    ∃ a b, xs=[a,b] ∧ a≠b := by
  cases xs with
  | nil => simp at len
  | cons a xs =>
    cases xs with
    | nil => simp at len
    | cons b xs =>
      have h : xs = [] := by simpa using len
      subst xs
      exact ⟨a,b,rfl,fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩

theorem neighbor [DecidableEq A] (es : Roster E) (L : E → A) (d : ∀ a, deg es L a = 2)
    (x : E) : ∃ y, y ≠ x ∧ ∀ z, L z = L x ↔ z=x ∨ z=y := by
  let p := fun e => decide (L e = L x)
  have len : (es.rows.filter p).length = 2 := by
    rw [← List.countP_eq_length_filter]
    exact d _
  obtain ⟨a,b,h,ne⟩ := pairOfLength _ (List.filter_sublist.nodup es.unique) len
  have k : ∀ z, L z = L x ↔ z=a ∨ z=b := by
    intro z
    have r : z ∈ es.rows.filter p ↔ L z = L x := by
      simp [p, es.all z]
    rw [← r, h]
    simp
  rcases (k x).mp rfl with e|e
  · subst x; exact ⟨b,Ne.symm ne,k⟩
  · subst x
    refine ⟨a, ne, fun z => ?_⟩
    rw [k, or_comm]

noncomputable def pairUp [DecidableEq A] (es : Roster E) (L : E → A)
    (d : ∀ a, deg es L a = 2) : Matching L := by
  let f (x : E) := Classical.choose (neighbor es L d x)
  have spec : ∀ x, f x ≠ x ∧ ∀ z, L z = L x ↔ z=x ∨ z=f x :=
    fun x => Classical.choose_spec (neighbor es L d x)
  refine ⟨f, fun x => (spec x).1, ?_, fun x => (spec x).2⟩
  intro x
  have e : L (f x) = L x := ((spec x).2 _).2 (Or.inr rfl)
  exact Eq.symm ((((spec (f x)).2 x).1 e.symm).resolve_left (Ne.symm (spec x).1))

theorem repeatIndex (xs : List E) (f : Nat → E) (covers : ∀ n, f n ∈ xs) :
    ∃ i j, i < j ∧ f i = f j := by
  induction xs generalizing f with
  | nil => have h := covers 0; simp at h
  | cons x xs ih =>
    by_cases hit : ∃ n, f n = x
    · obtain ⟨n,hn⟩ := hit
      by_cases again : ∃ m, n < m ∧ f m = x
      · obtain ⟨m,lt,hm⟩ := again
        exact ⟨n,m,lt,hn.trans hm.symm⟩
      · have h : ∀ m, f (n+1+m) ∈ xs := fun m =>
          (List.mem_cons.mp (covers _)).resolve_left (fun e => again ⟨_, by omega,e⟩)
        obtain ⟨i,j,lt,e⟩ := ih (fun m => f (n+1+m)) h
        exact ⟨n+1+i,n+1+j,by omega,e⟩
    · exact ih f (fun n => (List.mem_cons.mp (covers n)).resolve_left (fun e => hit ⟨_,e⟩))

theorem least (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ k, k<n ∧ P k
    · obtain ⟨k,l,h⟩ := smaller
      exact ih k l h
    · exact ⟨n,hn,fun k h => Nat.le_of_not_gt (fun l => smaller ⟨k,l,h⟩)⟩

def walk (f : E → E) (x : E) : Nat → E
  | 0 => x
  | n+1 => f (walk f x n)

theorem walk_add (f : E → E) (x : E) (a b : Nat) :
    walk f x (a+b) = walk f (walk f x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, walk, walk, ih]

theorem walk_inj {f : E → E} (inj : ∀ x y, f x = f y → x=y)
    (x y : E) (n : Nat) (e : walk f x n = walk f y n) : x=y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (inj _ _ e)

theorem period (es : Roster E) (f : E → E) (inj : ∀ x y, f x = f y → x=y) (x : E) :
    ∃ p, 0<p ∧ walk f x p=x ∧ ∀ n, 0<n → walk f x n=x → p≤n := by
  obtain ⟨i,j,l,e⟩ := repeatIndex es.rows (walk f x) (fun _ => es.all _)
  rw [show j = j-i+i by omega, walk_add] at e
  have ret := walk_inj inj _ _ i e
  obtain ⟨p,⟨pos,r⟩,mn⟩ :=
    least (fun t => 0<t ∧ walk f x t=x) (j-i) ⟨by omega,ret.symm⟩
  exact ⟨p,pos,r,fun n h k => mn n ⟨h,k⟩⟩


inductive Reach (host : E → H) (curr : E → C) (x : E) : E → Prop where
  | here : Reach host curr x x
  | next {a b} : Reach host curr x a → (host b=host a ∨ curr b=curr a) →
      Reach host curr x b

def Connected (host : E → H) (curr : E → C) := ∀ x y, Reach host curr x y
def Simple (host : E → H) (curr : E → C) :=
  ∀ x y, host x=host y → curr x=curr y → x=y

def Ring (host : E → H) (curr : E → C) (p : Nat) (x : E) :=
  2 ≤ p ∧ ∃ a b : Nat → E,
    a 0=x ∧ a p=x ∧
    (∀ i, host (a i)=host (b i) ∧ curr (b i)=curr (a (i+1))) ∧
    (∀ i j, i<p → j<p → a i = a j → i=j) ∧
    (∀ i j, i<p → j<p → b i = b j → i=j) ∧
    (∀ i j, a i ≠ b j) ∧
    ∀ y, ∃ i, i<p ∧ (y=a i ∨ y=b i)

section
omit [DecidableEq H] [DecidableEq C]
variable {host : E → H} {curr : E → C}
variable (l : Matching host) (r : Matching curr)

def tick (e : E) := r.move (l.move e)
def evenStep (x : E) := walk (tick l r) x
def oddStep (x : E) (n : Nat) := l.move (evenStep l r x n)

theorem inverseTick (x : E) : l.move (r.move (tick l r x)) = x := by
  rw [tick, r.inv, l.inv]

theorem injTick (x y : E) (e : tick l r x = tick l r y) : x=y := by
  have a := congrArg (fun t => l.move (r.move t)) e
  simpa only [inverseTick] using a

theorem odd_ne (n : Nat) (x : E) : evenStep l r x n ≠ l.move x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero => exact Ne.symm (l.free x)
    | succ n =>
      cases n with
      | zero => exact r.free (l.move x)
      | succ n =>
        intro bad
        have h := congrArg (fun t => l.move (r.move t)) bad
        change l.move (r.move (tick l r (walk (tick l r) x (n+1)))) = _ at h
        rw [inverseTick, Nat.add_comm n 1, walk_add] at h
        exact ih n (by omega) (tick l r x) h

theorem steps_disjoint (x : E) (i j : Nat) : evenStep l r x i ≠ oddStep l r x j := by
  intro e
  unfold oddStep evenStep at e
  rcases Nat.le_total j i with le|le
  · rw [show i=j+(i-j) by omega, walk_add] at e
    exact odd_ne l r _ _ e
  · have h := congrArg l.move e
    rw [l.inv, show j=i+(j-i) by omega, walk_add] at h
    exact odd_ne l r _ _ h.symm

theorem coverage (x : E) (p : Nat) (pos : 0<p) (ret : evenStep l r x p=x)
    (y : E) (path : Reach host curr x y) :
    ∃ i, i<p ∧ (y=evenStep l r x i ∨ y=oddStep l r x i) := by
  induction path with
  | here => exact ⟨0,pos,Or.inl rfl⟩
  | @next z y _ same ih =>
    obtain ⟨i,hi,e⟩ := ih
    have hold : ∃ i, i<p ∧ (z=evenStep l r x i ∨ z=oddStep l r x i) := ⟨i,hi,e⟩
    rcases same with a|b
    · rcases (l.fiber z y).mp a with eq|mv
      · exact eq.symm ▸ hold
      · refine ⟨i,hi,?_⟩
        rw [mv]
        rcases e with h|h
        · exact Or.inr (congrArg l.move h)
        · left; rw [h, oddStep, l.inv]
    · rcases (r.fiber z y).mp b with eq|mv
      · exact eq.symm ▸ hold
      · rw [mv]
        rcases e with h|h
        · rw [h]
          by_cases zero : i=0
          · subst i
            refine ⟨p-1,by omega, Or.inr ?_⟩
            change r.move x = _
            have ep : r.move (oddStep l r x (p-1)) = x := by
              change evenStep l r x (p-1+1) = x
              rwa [show p-1+1=p by omega]
            exact (congrArg r.move ep).symm.trans (r.inv _)
          · refine ⟨i-1,by omega, Or.inr ?_⟩
            have ep : r.move (oddStep l r x (i-1)) = evenStep l r x i := by
              change evenStep l r x (i-1+1) = _
              rw [show i-1+1=i by omega]
            exact (congrArg r.move ep).symm.trans (r.inv _)
        · rw [h]
          by_cases lt : i+1<p
          · exact ⟨i+1,lt,Or.inl rfl⟩
          · refine ⟨0,pos,Or.inl ?_⟩
            change evenStep l r x (i+1) = x
            rwa [show i+1=p by omega]

theorem different (x : E) (p : Nat)
    (mn : ∀ n, 0<n → evenStep l r x n=x → p≤n)
    (i j : Nat) (hi : i<p) (hj : j<p) (e : evenStep l r x i=evenStep l r x j) :
    i=j := by
  have comp : ∀ a b, b<p → evenStep l r x a=evenStep l r x b → b≤a := by
    intro a b lt h
    apply Nat.le_of_not_gt
    intro ltab
    unfold evenStep at h
    rw [show b=b-a+a by omega, walk_add] at h
    have k := mn (b-a) (by omega) (walk_inj (injTick l r) _ _ a h.symm)
    omega
  exact Nat.le_antisymm (comp j i hi e.symm) (comp i j hj e)

end


theorem const_one (xs : List A) : total xs (fun _ => 1)=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [total, ih, List.length_cons, Nat.add_comm]

theorem eq_length [DecidableEq A] (xs ys : Roster A) : xs.rows.length=ys.rows.length := by
  have sum := count_eq xs ys id
  have each : deg xs id = (fun _ => 1) := by
    funext x
    unfold deg
    have test : (fun y : A => decide (id y = x)) = (fun y => decide (x=y)) := by
      funext y
      simp [eq_comm]
    rw [test]
    exact oneHit _ xs.unique _ (xs.all _)
  rw [each,const_one] at sum
  exact sum.symm

theorem bijective_count [DecidableEq A] (xs : Roster A) (p : Nat) (f : Nat → A)
    (inj : ∀ i j, i<p → j<p → f i=f j → i=j)
    (surj : ∀ x, ∃ i, i<p ∧ f i=x) : p=xs.rows.length := by
  have nd : ((List.range p).map f).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne e
    exact ne (inj i j (List.mem_range.mp hi) (List.mem_range.mp hj) e)
  have all : ∀ x, x ∈ (List.range p).map f := by
    intro x
    obtain ⟨i,lt,h⟩ := surj x
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,h⟩
  have n := eq_length ⟨_,nd,all⟩ xs
  simpa using n

theorem covered [DecidableEq A] (es : Roster E) (L : E → A)
    (d : ∀ a, deg es L a = 2) (a : A) : ∃ y, L y=a := by
  apply Classical.byContradiction
  intro bad
  have z : deg es L a = 0 :=
    List.countP_eq_zero.mpr (fun y _ e => bad ⟨y,of_decide_eq_true e⟩)
  rw [d] at z
  omega

/-- The incidence order is forced. Each choice of starting edge picks a presentation. -/
theorem cycle (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (curr : E → C) (simple : Simple host curr) (conn : Connected host curr)
    (cap : ∀ x, deg es host x ≤ 2) (need : ∀ y, 2 ≤ deg es curr y)
    (many : hs.rows.length ≤ cs.rows.length) (x : E) :
    Ring host curr hs.rows.length x := by
  obtain ⟨_,_,hd,cd⟩ := saturation es hs cs host curr cap need many
  let l := pairUp es host hd
  let r := pairUp es curr cd
  obtain ⟨p,pos,ret,mn⟩ := period es (tick l r) (injTick l r) x
  have edges := coverage l r x p pos ret
  have dist := different l r x p mn
  have sep := steps_disjoint l r x
  have endpoints : ∀ n, host (evenStep l r x n)=host (oddStep l r x n) ∧
      curr (oddStep l r x n) = curr (evenStep l r x (n+1)) :=
    fun n => ⟨((l.fiber _ _).mpr (Or.inr rfl)).symm, ((r.fiber _ _).mpr (Or.inr rfl)).symm⟩
  have long : 2≤p := by
    apply Nat.le_of_not_gt
    intro short
    have eq : evenStep l r x (0+1)=evenStep l r x 0 := by
      change walk (tick l r) x 1 = x
      rwa [show 1=p by omega]
    have ec := (endpoints 0).2.trans (congrArg curr eq)
    exact sep 0 0 (simple _ _ (endpoints 0).1 ec.symm)
  have run : p=hs.rows.length := by
    apply bijective_count hs p (fun i => host (evenStep l r x i))
    · intro i j hi hj e
      rcases (l.fiber _ _).mp e with a|b
      · exact dist i j hi hj a
      · exact False.elim (sep i j b)
    · intro h
      obtain ⟨y,hy⟩ := covered es host hd h
      obtain ⟨i,hi,eq⟩ := edges y (conn x y)
      refine ⟨i,hi,?_⟩
      rcases eq with e|e
      · exact (congrArg host e).symm.trans hy
      · exact (endpoints i).1.trans ((congrArg host e).symm.trans hy)
  rw [← run]
  refine ⟨long, evenStep l r x, oddStep l r x, rfl, ret, endpoints, dist,
    ?_, fun i j => sep i j,fun y => edges y (conn x y)⟩
  intro i j hi hj h
  have k := congrArg l.move h
  rw [oddStep, oddStep, l.inv, l.inv] at k
  exact dist i j hi hj k


/-- Capacity slack and over-supported currents exactly account for a current deficit. -/
theorem deficit (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (curr : E → C)
    (cap : ∀ x, deg es host x ≤ 2) (need : ∀ y, 2 ≤ deg es curr y) :
    2*hs.rows.length = 2*cs.rows.length +
      total hs.rows (fun h => 2 - deg es host h) +
      total cs.rows (fun c => deg es curr c - 2) := by
  have twice : ∀ {A : Type} (xs : List A), total xs (fun _ => 2) = 2*xs.length := by
    intro A xs
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [total, List.length_cons, ih]; omega
  have h := split hs.rows (deg es host) (fun t => 2 - deg es host t)
  have c := split cs.rows (fun _ => 2) (fun t => deg es curr t - 2)
  have eqH : (fun t => deg es host t + (2 - deg es host t)) = (fun _ => 2) := by
    funext t
    have b := cap t
    omega
  have eqC : (fun t => 2 + (deg es curr t - 2)) = deg es curr := by
    funext t
    have b := need t
    omega
  rw [eqH, twice, count_eq es hs] at h
  rw [eqC, twice, count_eq es cs] at c
  omega

theorem uniqueMove {L : E → A} (l r : Matching L) (x : E) : l.move x = r.move x := by
  have e := (l.fiber x (l.move x)).mpr (Or.inr rfl)
  exact ((r.fiber x _).mp e).resolve_left (l.free x)

def swap [DecidableEq A] (x y z : A) : A := if z=x then y else if z=y then x else z

theorem swap_twice [DecidableEq A] (x y z : A) : swap x y (swap x y z)=z := by
  by_cases h : z=x
  · subst z
    by_cases k : y=x
    · subst y; simp [swap]
    · simp [swap,k]
  · by_cases k : z=y
    · subst z; simp [swap,h]
    · simp [swap,h,k]

def Anonymous [DecidableEq A] (R : A → A → Prop) :=
  ∀ x y a b, R a b → R (swap x y a) (swap x y b)

theorem complete [DecidableEq A] {R : A → A → Prop} (sym : Anonymous R)
    {a b : A} (ab : a≠b) (edge : R a b) (x y : A) (xy : x≠y) : R x y := by
  have nx : swap a x b ≠ x := by
    intro e
    have k := congrArg (swap a x) e
    rw [swap_twice] at k
    have j : swap a x x = a := by
      by_cases h : x=a
      · subst x; simp [swap]
      · simp [swap,h]
    exact ab (k.trans j).symm
  have a1 := sym a x a b edge
  have ax : swap a x a = x := by simp [swap]
  rw [ax] at a1
  have a2 := sym (swap a x b) y _ _ a1
  have xx : swap (swap a x b) y x = x := by rw [swap, if_neg (Ne.symm nx), if_neg xy]
  rw [xx] at a2
  simpa [swap] using a2

def Adj (host : E → H) (curr : E → C) (s t : H) : Prop :=
  s≠t ∧ ∃ e f, host e=s ∧ host f=t ∧ curr e=curr f

omit [DecidableEq H] [DecidableEq C] in
theorem twoTargets {host : E → H} {curr : E → C} (l : Matching host) (r : Matching curr)
    (x : E) {y : H} (edge : Adj host curr (host x) y) :
    y=host (r.move x) ∨ y=host (r.move (l.move x)) := by
  obtain ⟨ne,e,f,he,hf,h⟩ := edge
  have k := (r.fiber e f).mp h.symm
  have f' := k.resolve_left (fun eq => ne (he.symm.trans ((congrArg host eq).symm.trans hf)))
  rw [← hf,f']
  rcases (l.fiber x e).mp he with a|a
  · left; rw [a]
  · right; rw [a]

theorem four (xs : Roster A) (many : 4≤xs.rows.length) :
    ∃ a b c d : A, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by
  have nd := xs.unique
  generalize xs.rows = ys at nd many
  match ys with
  | [] | [_] | [_,_] | [_,_,_] => simp at many
  | a::b::c::d::_ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    exact ⟨a,b,c,d,nd.1.1,nd.1.2.1,nd.1.2.2.1,nd.2.1.1,nd.2.1.2.1,nd.2.2.1.1⟩

theorem no_anonymous (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (curr : E → C) (simple : Simple host curr)
    (cap : ∀ x, deg es host x ≤ 2) (need : ∀ y, 2 ≤ deg es curr y)
    (many : hs.rows.length ≤ cs.rows.length) (fourHosts : 4≤hs.rows.length) :
    ¬ Anonymous (Adj host curr) := by
  intro sym
  obtain ⟨_,_,hd,cd⟩ := saturation es hs cs host curr cap need many
  let l := pairUp es host hd
  let r := pairUp es curr cd
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd'⟩ := four hs fourHosts
  obtain ⟨x,hx⟩ := covered es host hd a
  subst a
  have same := ((r.fiber x (r.move x)).mpr (Or.inr rfl)).symm
  have ne : host x ≠ host (r.move x) := fun h => r.free x (simple x _ h same).symm
  have initial : Adj host curr (host x) (host (r.move x)) := ⟨ne,x,r.move x,rfl,rfl,same⟩
  have k := complete sym ne initial
  have B := twoTargets l r x (k _ _ ab)
  have C' := twoTargets l r x (k _ _ ac)
  have D := twoTargets l r x (k _ _ ad)
  rcases B with p|p <;> rcases C' with q|q <;> rcases D with t|t <;>
    first | exact bc (p.trans q.symm) | exact bd (p.trans t.symm) | exact cd' (q.trans t.symm)


/-- Express the cycle in the original two sorts, with an exact incidence predicate. -/
def LabelCycle (host : E → H) (curr : E → C) (p : Nat) : Prop :=
  2 ≤ p ∧ ∃ v : Nat → H, ∃ w : Nat → C,
    v p = v 0 ∧
    (∀ i j, i<p → j<p → v i=v j → i=j) ∧
    (∀ i j, i<p → j<p → w i=w j → i=j) ∧
    ∀ h c, (∃ e, host e=h ∧ curr e=c) ↔
      ∃ i, i<p ∧ w i=c ∧ (v i=h ∨ v (i+1)=h)

omit [DecidableEq H] [DecidableEq C] in
theorem readout {host : E → H} {curr : E → C} (l : Matching host) (r : Matching curr)
    {x : E} {p : Nat} (ring : Ring host curr p x) : LabelCycle host curr p := by
  obtain ⟨long,a,b,zero,wrap,adj,ainj,binj,disjoint,all⟩ := ring
  have lm : ∀ i, l.move (a i) = b i := by
    intro i
    have e := (l.fiber (a i) (b i)).mp (adj i).1.symm
    exact (e.resolve_left (Ne.symm (disjoint i i))).symm
  have rm : ∀ i, r.move (b i) = a (i+1) := by
    intro i
    have e := (r.fiber (b i) (a (i+1))).mp (adj i).2.symm
    exact (e.resolve_left (disjoint _ _)).symm
  refine ⟨long,fun i => host (a i),fun i => curr (b i),
      congrArg host (wrap.trans zero.symm),?_,?_,?_⟩
  · intro i j hi hj e
    rcases (l.fiber _ _).mp e with h|h
    · exact ainj _ _ hi hj h
    · exact False.elim (disjoint _ _ (h.trans (lm _)))
  · intro i j hi hj e
    rcases (r.fiber _ _).mp e with h|h
    · exact binj _ _ hi hj h
    · exact False.elim (disjoint _ _ (h.trans (rm _)).symm)
  · intro h c
    dsimp only
    constructor
    · rintro ⟨e,hE,cE⟩
      subst h; subst c
      obtain ⟨i,hi,eq⟩ := all e
      rcases eq with g|g
      · rw [g]
        by_cases z : i=0
        · subst i
          refine ⟨p-1,by omega,?_,Or.inr ?_⟩
          · rw [(adj _).2, show p-1+1=p by omega,wrap,zero]
          · rw [show p-1+1=p by omega,wrap,zero]
        · refine ⟨i-1,by omega,?_,Or.inr ?_⟩
          · rw [(adj _).2,show i-1+1=i by omega]
          · rw [show i-1+1=i by omega]
      · rw [g]
        exact ⟨i,hi,rfl,Or.inl (adj i).1⟩
    · rintro ⟨i,_,eq,h1|h2⟩
      · exact ⟨b i,(adj i).1.symm.trans h1,eq⟩
      · exact ⟨a (i+1),h2,(adj i).2.symm.trans eq⟩

theorem cycle_labels (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (curr : E → C) (simple : Simple host curr) (conn : Connected host curr)
    (cap : ∀ x, deg es host x ≤ 2) (need : ∀ y, 2 ≤ deg es curr y)
    (many : hs.rows.length ≤ cs.rows.length) (x : E) :
    LabelCycle host curr hs.rows.length := by
  obtain ⟨_,_,hd,cd⟩ := saturation es hs cs host curr cap need many
  exact readout (pairUp es host hd) (pairUp es curr cd)
    (cycle es hs cs host curr simple conn cap need many x)


/-- Injective maps preserving the two sorts are determined by one incidence.
    This conclusion concerns a fixed incidence relation. -/
structure Embedding (host : E → H) (curr : E → C) where
  send : E → E
  inj : ∀ x y, send x=send y → x=y
  left : ∀ x y, host x=host y → host (send x)=host (send y)
  right : ∀ x y, curr x=curr y → curr (send x)=curr (send y)

theorem respects {L : E → A} (l : Matching L) (s : E → E)
    (inj : ∀ x y, s x=s y → x=y) (keeps : ∀ x y, L x=L y → L (s x)=L (s y))
    (x : E) : s (l.move x) = l.move (s x) := by
  have k := keeps _ _ ((l.fiber x (l.move x)).mpr (Or.inr rfl))
  exact ((l.fiber (s x) _).mp k).resolve_left (fun e => l.free x (inj _ _ e))

omit [DecidableEq H] [DecidableEq C] in
theorem rigidity {host : E → H} {curr : E → C} (l : Matching host) (r : Matching curr)
    (conn : Connected host curr) (F G : Embedding host curr)
    (x : E) (same : F.send x=G.send x) : ∀ y, F.send y=G.send y := by
  intro y
  induction conn x y with
  | here => exact same
  | @next a b _ edge ih =>
    rcases edge with h|h
    · rcases (l.fiber a b).mp h with eq|eq
      · rwa [eq]
      · rw [eq, respects l _ F.inj F.left, respects l _ G.inj G.left,ih]
    · rcases (r.fiber a b).mp h with eq|eq
      · rwa [eq]
      · rw [eq, respects r _ F.inj F.right, respects r _ G.inj G.right,ih]



theorem total_indicator (xs : List A) (f : A → Nat) (p : A → Bool)
    (h : ∀ x, p x = true → 0 < f x) : xs.countP p ≤ total xs f := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    rw [List.countP_cons, total]
    split
    · have k := h a ‹p a=true›; omega
    · omega

theorem exceptions (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (curr : E → C)
    (cap : ∀ x, deg es host x ≤ 2) (need : ∀ y, 2 ≤ deg es curr y) :
    hs.rows.countP (fun h => decide (deg es host h < 2)) +
      cs.rows.countP (fun c => decide (2 < deg es curr c)) ≤
      2*(hs.rows.length - cs.rows.length) := by
  have k := deficit es hs cs host curr cap need
  have a := total_indicator hs.rows (fun h => 2-deg es host h)
    (fun h => decide (deg es host h < 2))
    (fun _ h => Nat.sub_pos_of_lt (of_decide_eq_true h))
  have b := total_indicator cs.rows (fun c => deg es curr c-2)
    (fun c => decide (2 < deg es curr c))
    (fun _ h => Nat.sub_pos_of_lt (of_decide_eq_true h))
  omega

/-- No starting edge, cyclic order or frame is given as an input. -/
theorem unrooted (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (curr : E → C) (simple : Simple host curr) (conn : Connected host curr)
    (cap : ∀ x, deg es host x ≤ 2) (need : ∀ y, 2 ≤ deg es curr y)
    (many : hs.rows.length ≤ cs.rows.length) (occupied : 0 < hs.rows.length) :
    LabelCycle host curr hs.rows.length := by
  obtain ⟨_,count,_,_⟩ := saturation es hs cs host curr cap need many
  have positive : 0 < es.rows.length := by omega
  have seed : ∃ x : E, True := by
    cases eq : es.rows with
    | nil => rw [eq] at positive; simp at positive
    | cons x _ => exact ⟨x,trivial⟩
  obtain ⟨x,_⟩ := seed
  exact cycle_labels es hs cs host curr simple conn cap need many x


theorem degree_count [DecidableEq A] (es : Roster E) (xs : Roster A) (L : E → A)
    (k : Nat) (d : ∀ x, deg es L x=k) : es.rows.length=k*xs.rows.length := by
  rw [← count_eq es xs L, funext d]
  generalize xs.rows = ys
  induction ys with
  | nil => simp [total]
  | cons a ys ih => rw [total,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem regular (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (curr : E → C) (k : Nat)
    (dh : ∀ h, deg es host h=k) (dc : ∀ c, deg es curr c=2) :
    2*cs.rows.length=k*hs.rows.length :=
  (degree_count es cs curr 2 dc).symm.trans (degree_count es hs host k dh)

/-- A connected system of exact degrees two needs no extra numerical premise
    about the current count. -/
theorem binary_cycle (es : Roster E) (hs : Roster H) (cs : Roster C)
    (host : E → H) (curr : E → C) (simple : Simple host curr) (conn : Connected host curr)
    (dh : ∀ h, deg es host h=2) (dc : ∀ c, deg es curr c=2)
    (occupied : 0 < hs.rows.length) : LabelCycle host curr hs.rows.length := by
  have count := regular es hs cs host curr 2 dh dc
  exact unrooted es hs cs host curr simple conn
    (fun x => Nat.le_of_eq (dh x)) (fun y => Nat.le_of_eq (dc y).symm) (by omega) occupied

/-- At degree one, every step stays on the same current. -/
theorem paired (es : Roster E) (hs : Roster H)
    (host : E → H) (curr : E → C) (conn : Connected host curr)
    (dh : ∀ h, deg es host h=1) (dc : ∀ c, deg es curr c=2) :
    hs.rows.length ≤ 2 := by
  have same : ∀ a b, host b=host a → b=a := by
    intro a b h
    let p := fun e => decide (host e=host a)
    have len : (es.rows.filter p).length = 1 := by
      rw [← List.countP_eq_length_filter]
      exact dh _
    have ha : a ∈ es.rows.filter p := List.mem_filter.mpr ⟨es.all _, by simp [p]⟩
    have hb : b ∈ es.rows.filter p := List.mem_filter.mpr ⟨es.all _, by simp [p,h]⟩
    generalize es.rows.filter p = xs at len ha hb
    cases xs with
    | nil => simp at len
    | cons t ys =>
      have z : ys=[] := by simpa using len
      subst ys
      simp at ha hb
      exact hb.trans ha.symm
  have fixes : ∀ x y, curr y = curr x := by
    intro x y
    induction conn x y with
    | here => rfl
    | @next a b _ edge ih =>
      rcases edge with h|h
      · rw [same _ _ h,ih]
      · exact h.trans ih
  have he := degree_count es hs host 1 dh
  cases eq : es.rows with
  | nil => rw [eq,List.length_nil] at he; omega
  | cons x xs =>
    have k := dc (curr x)
    unfold deg at k
    rw [List.countP_eq_length_filter] at k
    have all : es.rows.filter (fun e => decide (curr e=curr x)) = es.rows := by
      apply List.filter_eq_self.mpr
      intro y _
      exact decide_eq_true (fixes x y)
    rw [all] at k
    omega

end Distinctions.Observer.Places
