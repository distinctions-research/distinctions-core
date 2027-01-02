module

public import Std

@[expose] public section

/-!
# A ring of homogeneous intervals

Each role has two physical mates. False means its A mate is active, true
means its B mate is active. Role names are ghosts used to trace persistent
positions. Contact guards never compare them. The list presentation starts
at any seam. Every entry denotes a nonempty interval with a shortcut from
its head to its own tail. The model assumes this interval representation
and the local socket rewrites implementing the transitions below.
-/
namespace ReturnHome.Ring
variable {I : Type}

structure Block (I : Type) where
  b : Bool
  head : I
  tail : List I
abbrev Circle (I : Type) := List (Block I)

def members (s : Circle I) := s.flatMap fun x => x.head :: x.tail
def newRoles (s : Circle I) := s.flatMap fun x => if x.b then x.head :: x.tail else []

inductive Event (I : Type) where
  | form (head : I) (tail : List I)
  | reopen
  | swap (role : I)
  | peel
  | grow
  | turn
  | work
  deriving DecidableEq

/-- One physical handoff requires a singleton interval. Work may leave the
control state unchanged. A turn is a change of the seam used for display. -/
inductive Move : Circle I → Event I → Circle I → Prop
  | work (s : Circle I) : Move s .work s
  | turn (p q : Circle I) : Move (p++q) .turn (q++p)
  | peel (p q : Circle I) (b : Bool) (i j : I) (t : List I) :
      Move (p ++ ⟨b,i,j::t⟩ :: q) .peel (p ++ ⟨b,i,[]⟩ :: ⟨b,j,t⟩ :: q)
  | grow (p q : Circle I) (b : Bool) (i j : I) (t : List I) :
      Move (p ++ ⟨b,i,[]⟩ :: ⟨b,j,t⟩ :: q) .grow (p ++ ⟨b,i,j::t⟩ :: q)
  | swap (p q : Circle I) (b : Bool) (i : I) :
      Move (p ++ ⟨b,i,[]⟩ :: q) (.swap i) (p ++ ⟨!b,i,[]⟩ :: q)

inductive Inside : Circle I → List (Event I) → Circle I → Prop
  | nil (u : Circle I) : Inside u [] u
  | one {u v : Circle I} {e : Event I} : Move u e v → Inside u [e] v
  | thenDo {u v w : Circle I} {p q : List (Event I)} :
      Inside u p v → Inside v q w → Inside u (p++q) w

/-- None hides everything outside the current sealed episode. That
environment can change the membership arbitrarily. The only way in is
formation with exactly one nonempty, all-A interval. -/
inductive History : Option (Circle I) → List (Event I) → Prop
  | start : History none []
  | outside {log : List (Event I)} : History none log → History none (log ++ [.work])
  | form {log : List (Event I)} (i : I) (t : List I) (nd : (i::t).Nodup) :
      History none log → History (some [⟨false,i,t⟩]) (log ++ [.form i t])
  | reopen {log : List (Event I)} {i : I} {t : List I} :
      History (some [⟨false,i,t⟩]) log → History none (log ++ [.reopen])
  | inside {log : List (Event I)} {u v : Circle I} {e : Event I} :
      History (some u) log → Move u e v → History (some v) (log ++ [e])

theorem move_members {s t : Circle I} {e : Event I} (m : Move s e t) :
    (members s).Perm (members t) := by
  cases m with
  | turn p q => simp only [members,List.flatMap_append]; exact List.perm_append_comm
  | _ => simp [members]

theorem inside_members {s t : Circle I} {l : List (Event I)} (p : Inside s l t) :
    (members s).Perm (members t) := by
  induction p with
  | nil => exact .refl _
  | one h => exact move_members h
  | thenDo _ _ a b => exact a.trans b

def interior : Event I → Bool
  | .form _ _ | .reopen => false
  | _ => true

theorem no_boundary {s t : Circle I} {l : List (Event I)} (p : Inside s l t) :
    l.all interior = true := by
  induction p with
  | nil => rfl
  | one h => cases h <;> rfl
  | thenDo _ _ a b => simp [a,b]

theorem last {s : Option (Circle I)} {log : List (Event I)}
    (h : History s log) (u : Circle I) (eq : s = some u) :
    ∃ pre i t rest, History none pre ∧ (i::t).Nodup ∧
      log = (pre ++ [.form i t]) ++ rest ∧ Inside [⟨false,i,t⟩] rest u := by
  induction h generalizing u with
  | start | outside | reopen => contradiction
  | @form l i t nd outside =>
    cases eq
    exact ⟨l,i,t,[],outside,nd,by simp,.nil _⟩
  | @inside l v w e prior m ih =>
    cases eq
    obtain ⟨pre,i,t,rest,o,nd,q,path⟩ := ih _ rfl
    exact ⟨pre,i,t,rest++[e],o,nd,by rw [q,List.append_assoc],path.thenDo (.one m)⟩

variable [DecidableEq I]

/-- Each individual B-activity bit toggles precisely on its own exchange.
Using counts makes the argument independent of cyclic presentation. -/
theorem one_parity {s t : Circle I} {e : Event I} (m : Move s e t) (x : I) :
    ((newRoles s).count x + [e].count (.swap x)) % 2 = (newRoles t).count x % 2 := by
  cases m with
  | work => simp
  | turn p q =>
    simp [newRoles,List.count_append,Nat.add_comm]
  | peel p q b i j t => cases b <;> simp [newRoles]
  | grow p q b i j t => cases b <;> simp [newRoles]
  | swap p q b i =>
    by_cases h : i = x
    · subst i
      cases b <;> simp [newRoles,List.count_append] <;> omega
    · cases b <;> simp [newRoles,List.count_append,h]

theorem parity {s t : Circle I} {l : List (Event I)} (p : Inside s l t) (x : I) :
    ((newRoles s).count x + l.count (.swap x)) % 2 = (newRoles t).count x % 2 := by
  induction p with
  | nil => simp
  | one h => exact one_parity h x
  | thenDo _ _ a b =>
    rw [List.count_append]
    omega

/-- A one-interval B seal witnesses a previous simultaneous A cohort of
these very roles, and every role changed holders an odd number of times
since the last closure. Even histories with openings and other memberships
are allowed before that closure. -/
theorem certificate {i : I} {t : List I} {log : List (Event I)}
    (h : History (some [⟨true,i,t⟩]) log) :
    (i::t).Nodup ∧
    ∃ pre j r suffix, History none pre ∧ History (some [⟨false,j,r⟩]) (pre ++ [.form j r]) ∧
      log = (pre ++ [.form j r]) ++ suffix ∧ suffix.all interior = true ∧
      Inside [⟨false,j,r⟩] suffix [⟨true,i,t⟩] ∧ (j::r).Perm (i::t) ∧
      ∀ x ∈ i::t, suffix.count (.swap x) % 2 = 1 := by
  obtain ⟨pre,j,r,rest,o,nd,eq,path⟩ := last h _ rfl
  have pm : (j::r).Perm (i::t) := by simpa [members] using inside_members path
  have uniq := pm.nodup nd
  refine ⟨uniq,pre,j,r,rest,o,.form j r nd o,eq,no_boundary path,path,pm,?_⟩
  intro x hx
  have c : (i::t).count x = 1 := by rw [uniq.count,ite_eq_left hx]
  have p := parity path x
  simp only [newRoles,List.flatMap_cons,List.flatMap_nil,Bool.false_eq_true,
    ↓reduceIte,List.append_nil,List.count_nil,Nat.zero_add] at p
  rw [c] at p
  exact p

/-! ## The full cube of singleton exchanges -/

def cube (f : I → Bool) (xs : List I) : Circle I :=
  xs.map fun i => ⟨f i,i,[]⟩
def uniform (b : Bool) := cube (I := I) (fun _ => b)

omit [DecidableEq I] in
theorem exposed (b : Bool) (i : I) (t : List I) (p : Circle I) :
    Inside (p ++ [⟨b,i,t⟩]) (List.replicate t.length .peel) (p ++ uniform b (i::t)) ∧
    Inside (p ++ uniform b (i::t)) (List.replicate t.length .grow) (p ++ [⟨b,i,t⟩]) := by
  induction t generalizing i p with
  | nil => exact ⟨.nil _,.nil _⟩
  | cons j t ih =>
    obtain ⟨l,r⟩ := ih j (p++[⟨b,i,[]⟩])
    have a := Inside.thenDo (Inside.one (Move.peel p [] b i j t)) (by
      simpa [List.append_assoc] using l :
        Inside _ (List.replicate t.length .peel) (p ++ ⟨b,i,[]⟩ :: uniform b (j::t)))
    simp only [List.append_assoc,List.cons_append,List.nil_append] at r
    have c := Inside.thenDo r (Inside.one (Move.grow p [] b i j t))
    constructor
    · simpa [uniform,cube,List.replicate_succ] using a
    · simpa [uniform,cube,List.replicate_succ'] using c

def toggle (f : I → Bool) (i j : I) := if i = j then !(f j) else f j

theorem untouched (f : I → Bool) (i : I) (xs : List I) (no : i ∉ xs) :
    cube (toggle f i) xs = cube f xs := by
  apply List.map_congr_left
  intro j hj
  have ne : i ≠ j := fun e => no (e.symm ▸ hj)
  simp [toggle,ne]

theorem arbitrary_vertex (f : I → Bool) (i : I) (xs : List I) (nd : xs.Nodup) (hi : i ∈ xs) :
    Move (cube f xs) (.swap i) (cube (toggle f i) xs) := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hi
  obtain ⟨_,ndq,apart⟩ := List.nodup_append.mp nd
  have hp : i ∉ p := fun h => apart i h i (by simp) rfl
  have hq := (List.nodup_cons.mp ndq).1
  have a := untouched f i p hp
  have b := untouched f i q hq
  have shift (g : I → Bool) : cube g (p++i::q) = cube g p ++ ⟨g i,i,[]⟩ :: cube g q := by
    simp [cube]
  rw [shift,shift,a,b,show toggle f i i = !(f i) by simp [toggle]]
  exact Move.swap _ _ _ _

def switches (order : List I) (f : I → Bool) (j : I) :=
  if j ∈ order then !(f j) else f j

theorem any_subset (f : I → Bool) (xs order : List I) (nd : xs.Nodup)
    (unique : order.Nodup) (sub : order ⊆ xs) :
    Inside (cube f xs) (order.map Event.swap) (cube (switches order f) xs) := by
  induction order generalizing f with
  | nil =>
    have eq : switches [] f = f := by funext j; simp [switches]
    rw [eq]
    exact .nil _
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp unique
    have eq : switches (i::t) f = switches t (toggle f i) := by
      funext j
      by_cases e : i = j
      · subst j
        simp [switches,toggle,hi]
      · simp [switches,toggle,e,Ne.symm e]
    rw [eq]
    have tail := ih (toggle f i) ht (fun _ hj => sub (List.mem_cons_of_mem _ hj))
    exact .thenDo (.one (arbitrary_vertex f i xs nd (sub (by simp)))) tail

theorem all_swaps (order : List I) (i : I) (t : List I) (nd : (i::t).Nodup)
    (perm : order.Perm (i::t)) :
    Inside (uniform false (i::t)) (order.map Event.swap) (uniform true (i::t)) := by
  have h := any_subset (fun _ => false) (i::t) order nd (perm.symm.nodup nd)
    (fun _ hj => perm.mem_iff.mp hj)
  have eq : cube (switches order (fun _ => false)) (i::t) = uniform true (i::t) := by
    apply List.map_congr_left
    intro x hx
    simp [switches,perm.mem_iff.mpr hx]
  rw [eq] at h
  exact h

def transfer (order : List I) (n : Nat) :=
  List.replicate n (Event.peel : Event I) ++ order.map Event.swap ++ List.replicate n .grow

theorem every_order (order : List I) (i : I) (t : List I) (nd : (i::t).Nodup)
    (perm : order.Perm (i::t)) :
    Inside [⟨false,i,t⟩] (transfer order t.length) [⟨true,i,t⟩] := by
  have a := (exposed false i t []).1
  have b := all_swaps order i t nd perm
  have c := (exposed true i t []).2
  exact (a.thenDo b).thenDo c

omit [DecidableEq I] in
theorem extend {s t : Circle I} {l log : List (Event I)}
    (h : History (some s) log) (p : Inside s l t) :
    History (some t) (log ++ l) := by
  induction p generalizing log with
  | nil => simpa using h
  | one m => exact .inside h m
  | thenDo _ _ a b => rw [← List.append_assoc]; exact b (a h)

theorem achieved (order : List I) (i : I) (t : List I)
    (nd : (i::t).Nodup) (perm : order.Perm (i::t)) :
    History (some [⟨true,i,t⟩]) ([.form i t] ++ transfer order t.length) :=
  extend (.form i t nd .start) (every_order order i t nd perm)

end ReturnHome.Ring

namespace ReturnHome.Ring
variable {I : Type}

/-! ## Sharp internal contact distance
Display changes and work that preserves control have zero cost. -/

def value (x : Block I) : Nat := if x.b then 2 + 3*x.tail.length else 1
def score (u : Circle I) := (u.map value).sum
def cost : Event I → Nat
  | .swap _ | .peel | .grow => 1
  | _ => 0
def expense (l : List (Event I)) := (l.map cost).sum

@[simp] theorem score_append (p q : Circle I) :
    score (p++q) = score p + score q := by simp [score]
@[simp] theorem score_cons (a : Block I) (p : Circle I) :
    score (a::p) = value a + score p := by simp [score]
@[simp] theorem expense_append (p q : List (Event I)) :
    expense (p++q) = expense p + expense q := by simp [expense]

theorem local_score {s t : Circle I} {e : Event I} (h : Move s e t) :
    score t ≤ score s + cost e ∧ score s ≤ score t + cost e := by
  cases h with
  | work => simp [cost]
  | turn => simp [cost,Nat.add_comm]
  | grow p q b i j t | peel p q b i j t => cases b <;> simp [value,cost] <;> omega
  | swap p q b i => cases b <;> simp [value,cost] <;> omega

theorem distance {s t : Circle I} {l : List (Event I)} (p : Inside s l t) :
    score t ≤ score s + expense l ∧ score s ≤ score t + expense l := by
  induction p with
  | nil => simp [expense]
  | one h => simpa [expense] using local_score h
  | thenDo _ _ a b => rw [expense_append]; omega

theorem lower {i j : I} {t r : List I} {l : List (Event I)}
    (p : Inside [⟨false,i,t⟩] l [⟨true,j,r⟩]) : 1 + 3*r.length ≤ expense l := by
  have h := (distance p).1
  simp only [score_cons,value] at h
  simp at h
  omega

theorem units_expense (e : Event I) (he : cost e = 1) (n : Nat) :
    expense (List.replicate n e) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,expense,List.map_cons,List.sum_cons,he] at ih ⊢
    omega

theorem exchange_expense (order : List I) : expense (order.map Event.swap) = order.length := by
  induction order with
  | nil => rfl
  | cons a t ih =>
    simp only [expense,List.map_cons,List.sum_cons,List.length_cons,cost] at ih ⊢
    omega

theorem optimal [DecidableEq I] (order : List I) (i : I) (t : List I)
    (nd : (i::t).Nodup) (perm : order.Perm (i::t)) :
    Inside [⟨false,i,t⟩] (transfer order t.length) [⟨true,i,t⟩] ∧
    expense (transfer order t.length) = 1 + 3*t.length := by
  refine ⟨every_order order i t nd perm,?_⟩
  unfold transfer
  rw [expense_append,expense_append,exchange_expense,units_expense _ rfl,
      units_expense _ rfl,perm.length_eq,List.length_cons]
  omega

theorem singleton_score (xs : List I) : score (uniform true xs) = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i t ih =>
    change score (⟨true,i,[]⟩ :: uniform true t) = _
    simp [value,ih]
    omega

/-- Every cyclic seam choice is equally near the all-B singleton chart. -/
theorem nearest (p q : List I) (i : I) (t : List I) (seam : q ++ p = i::t) :
    (∃ l, Inside (uniform true (p++q)) l [⟨true,i,t⟩] ∧ expense l = t.length) ∧
    (∀ l, Inside (uniform true (p++q)) l [⟨true,i,t⟩] → t.length ≤ expense l) := by
  constructor
  · have rot : Move (uniform true (p++q)) .turn (uniform true (i::t)) := by
      rw [← seam]
      simpa [uniform,cube] using Move.turn (uniform true p) (uniform true q)
    have c := Inside.thenDo (.one rot) (exposed true i t []).2
    refine ⟨_,c,?_⟩
    rw [expense_append,units_expense _ rfl]
    simp [expense,cost]
  · intro l h
    have a := (distance h).1
    have size : (p++q).length = t.length+1 := by
      have x := congrArg List.length seam
      simp only [List.length_append,List.length_cons] at x ⊢
      omega
    rw [singleton_score,size] at a
    simp [value] at a
    omega

/-! ## Possible detours through reopening
An outside state may contain arbitrary changes in material membership.
Its only entrance to this ring is a single all-A block. -/
def elevation : Option (Circle I) → Nat
  | none => 1
  | some u => score u

inductive Route : Option (Circle I) → List (Event I) → Option (Circle I) → Prop
  | internal {s t : Circle I} {l : List (Event I)} :
      Inside s l t → Route (some s) l (some t)
  | outside (l : List (Event I)) : Route none l none
  | release (i : I) (r : List I) : Route (some [⟨false,i,r⟩]) [.reopen] none
  | form (i : I) (r : List I) : Route none [.form i r] (some [⟨false,i,r⟩])
  | seq {u v w : Option (Circle I)} {l r : List (Event I)} :
      Route u l v → Route v r w → Route u (l++r) w

theorem history_route {u : Option (Circle I)} {l : List (Event I)}
    (h : History u l) : Route none l u := by
  induction h with
  | start | outside => exact .outside _
  | form _ _ _ _ ih => exact .seq ih (.form _ _)
  | reopen _ ih => exact .seq ih (.release _ _)
  | inside _ m ih => exact .seq ih (.internal (.one m))

theorem detour_bound {s t : Option (Circle I)} {l : List (Event I)} (p : Route s l t) :
    elevation t ≤ elevation s + expense l ∧ elevation s ≤ elevation t + expense l := by
  induction p with
  | internal h => exact distance h
  | outside => omega
  | release | form => simp [elevation,score,value,expense,cost]
  | seq _ _ a b => rw [expense_append]; omega

/-- No detour through open material gives a shorter route to this seal.
The bound holds even if all outside changes have zero cost. -/
theorem nearest_with_detours (p q : List I) (i : I) (t : List I) (seam : q ++ p = i::t) :
    (∃ l, Route (some (uniform true (p++q))) l (some [⟨true,i,t⟩]) ∧
      expense l = t.length) ∧
    (∀ l, Route (some (uniform true (p++q))) l (some [⟨true,i,t⟩]) →
      t.length ≤ expense l) := by
  obtain ⟨l,h,c⟩ := (nearest p q i t seam).1
  refine ⟨⟨l,.internal h,c⟩,?_⟩
  intro r hr
  have a := (detour_bound hr).1
  have size : (p++q).length = t.length+1 := by
    have x := congrArg List.length seam
    simp only [List.length_append,List.length_cons] at x ⊢
    omega
  simp [elevation,singleton_score,size,value] at a
  omega

theorem transfer_bound {i j : I} {r t : List I} {l : List (Event I)}
    (h : Route (some [⟨false,i,r⟩]) l (some [⟨true,j,t⟩])) :
    1 + 3*t.length ≤ expense l := by
  have a := (detour_bound h).1
  simp [elevation,value] at a
  omega

/-! In a shortest path from all-B singletons, every paid contact is growth. -/
def growth : Event I → Nat
  | .grow => 1
  | _ => 0
def grows (l : List (Event I)) := (l.map growth).sum
def blocks : Option (Circle I) → Nat
  | none => 1
  | some s => s.length

theorem growth_append (l r : List (Event I)) :
    grows (l++r) = grows l + grows r := by simp [grows]

theorem growth_bound {s t : Circle I} {l : List (Event I)} (h : Inside s l t) :
    s.length ≤ t.length + grows l := by
  induction h with
  | nil => simp [grows]
  | one m => cases m <;> simp [grows,growth] <;> omega
  | thenDo _ _ a b => rw [growth_append]; omega

theorem route_growth {s t : Option (Circle I)} {l : List (Event I)} (h : Route s l t) :
    blocks s ≤ blocks t + grows l := by
  induction h with
  | internal h => exact growth_bound h
  | outside => omega
  | release | form => simp [blocks,grows,growth]
  | seq _ _ a b => rw [growth_append]; omega

theorem paid_growth (l : List (Event I)) : grows l ≤ expense l ∧
    (grows l = expense l → ∀ e ∈ l, cost e = 1 → e = .grow) := by
  induction l with
  | nil => simp [grows,expense]
  | cons a l ih =>
    have ha : growth a ≤ cost a := by cases a <;> simp [growth,cost]
    change growth a + grows l ≤ cost a + expense l ∧
      (growth a + grows l = cost a + expense l → ∀ e ∈ a::l, cost e = 1 → e = .grow)
    refine ⟨by omega,?_⟩
    intro h e he ce
    rcases List.mem_cons.mp he with eq|mem
    · subst e
      have eq := show growth a = 1 by omega
      cases a <;> simp [growth] at eq ⊢
    · exact ih.2 (by omega) e mem ce

theorem minimum_moves {xs : List I} {i : I} {t : List I} {l : List (Event I)}
    (size : xs.length = t.length+1)
    (route : Route (some (uniform true xs)) l (some [⟨true,i,t⟩]))
    (short : expense l = t.length) :
    grows l = t.length ∧ ∀ e ∈ l, cost e = 1 → e = .grow := by
  have lowerG := route_growth route
  simp only [blocks,uniform,cube,List.length_map,List.length_cons,List.length_nil] at lowerG
  have costG := paid_growth l
  exact ⟨by omega,costG.2 (by omega)⟩


/-- Directed cyclic order, defined as the relation generated by changes
of the displayed start. No reflection or arbitrary permutation is allowed. -/
inductive Cyclic : List I → List I → Prop
  | fixed (xs : List I) : Cyclic xs xs
  | shift (p q : List I) : Cyclic (p++q) (q++p)
  | chain {xs ys zs : List I} : Cyclic xs ys → Cyclic ys zs → Cyclic xs zs

theorem same_cycle {s t : Circle I} {l : List (Event I)} (p : Inside s l t) :
    Cyclic (members s) (members t) := by
  induction p with
  | nil => exact .fixed _
  | one h =>
    cases h with
    | turn p q => simp only [members,List.flatMap_append]; exact .shift _ _
    | _ => simp only [members,List.flatMap_append,List.flatMap_cons,List.cons_append,
             List.nil_append]; exact .fixed _
  | thenDo _ _ a b => exact .chain a b

/-- The constructive optimum also holds if the final seam is prescribed
at a cyclically different position. -/
theorem any_seam [DecidableEq I] (order p q : List I) (i j : I) (t r : List I)
    (nd : (i::t).Nodup) (perm : order.Perm (i::t))
    (source : p ++ q = i::t) (target : q ++ p = j::r) :
    ∃ l, Inside [⟨false,i,t⟩] l [⟨true,j,r⟩] ∧ expense l = 1 + 3*r.length := by
  obtain ⟨lastPart,hg,cg⟩ := (nearest p q j r target).1
  rw [source] at hg
  have first := (exposed false i t []).1
  have whole := (first.thenDo (all_swaps order i t nd perm)).thenDo hg
  have lens : t.length = r.length := by
    have h₁ := congrArg List.length source
    have h₂ := congrArg List.length target
    simp only [List.length_append,List.length_cons] at h₁ h₂
    omega
  refine ⟨_,whole,?_⟩
  rw [expense_append,expense_append,cg,exchange_expense,units_expense _ rfl,
      perm.length_eq,List.length_cons]
  omega

#print axioms certificate
#print axioms same_cycle
#print axioms arbitrary_vertex
#print axioms any_subset
#print axioms achieved
#print axioms lower
#print axioms optimal
#print axioms nearest
#print axioms history_route
#print axioms detour_bound
#print axioms nearest_with_detours
#print axioms transfer_bound
#print axioms minimum_moves
#print axioms any_seam

end ReturnHome.Ring
