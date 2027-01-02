module

public import Std

@[expose] public section

/-!
# ReturnHome VIII. A finite witness and its exact scope

The first theorem applies to any positive multiset rewrite system. The
second construction uses persistent bonds. Paths and their internal
segments are represented by lengths in the proof, which are inaccessible to
participants. The local guards are expressed by occupied sockets, incident
links and the state of the adjacent body. Endpoint names and list positions
are for the proof only.
-/
namespace ReturnHome.Boundary

/-! ## Anonymous contacts and the untouched original -/

abbrev Event (A : Type) := List A × List A
abbrev Table (A : Type) := List A → List A → Prop
variable {A : Type} {R : Table A}

/-- Event logs contain only the actual participants. Permuting a bag is
a change of presentation. No absence test on the rest of the bag occurs. -/
inductive History (R : Table A) : List A → List (Event A) → List A → Prop
  | change {s t : List A} (p : s.Perm t) : History R s [] t
  | fire {x y : List A} (contact : R x y) (rest : List A) :
      History R (x ++ rest) [(x,y)] (y ++ rest)
  | seq {s t u : List A} {l r : List (Event A)} :
      History R s l t → History R t r u → History R s (l ++ r) u

theorem untouched {s t : List A} {log : List (Event A)}
    (h : History R s log t) (extra : List A) :
    History R (s ++ extra) log (t ++ extra) := by
  induction h with
  | change p => exact .change (p.append_right _)
  | fire act rest => simpa only [List.append_assoc] using History.fire act (rest ++ extra)
  | seq _ _ l r => exact .seq l r

/-- A local certificate may itself be an entire finite pattern, provided
the observation survives addition of a disconnected spectator. -/
theorem spectator {s t : List A} {log : List (Event A)}
    (allowed report : List A → Prop) (old : A → Prop)
    (h : History R s log t) (initial : allowed s) (seen : report t)
    (extras : List A) (missed : ∃ a ∈ extras, old a)
    (extend : ∀ u, allowed u → allowed (u ++ extras))
    (persists : ∀ u, report u → report (u ++ extras)) :
    ∃ s' t', allowed s' ∧ History R s' log t' ∧ report t' ∧ ∃ a ∈ t', old a := by
  obtain ⟨a,ha,ho⟩ := missed
  exact ⟨_,_,extend _ initial, untouched h extras, persists _ seen,
         a,List.mem_append_right _ ha,ho⟩

theorem no_global {s t : List A} {log : List (Event A)} (allowed : List A → Prop)
    (old : A → Prop) (o flag : A) (ho : old o)
    (extend : ∀ u, allowed u → allowed (u ++ [o]))
    (sound : ∀ u v l, allowed u → History R u l v → flag ∈ v → ∀ a ∈ v, ¬old a)
    (initial : allowed s) (h : History R s log t) : flag ∉ t := by
  intro hf
  have e := untouched h [o]
  exact sound _ _ _ (extend _ initial) e (List.mem_append_left _ hf) o
    (List.mem_append_right _ (by simp)) ho

def Can (R : Table A) (s t : List A) := ∃ log, History R s log t

namespace Can
variable {s t u : List A}

theorem change (p : s.Perm t) : Can R s t := ⟨_,.change p⟩
theorem refl (s : List A) : Can R s s := change (.refl s)
theorem one (h : R s t) (rest : List A) : Can R (s ++ rest) (t ++ rest) :=
  ⟨_,.fire h rest⟩
theorem seq (p : Can R s t) (q : Can R t u) : Can R s u := by
  obtain ⟨_,hp⟩ := p
  obtain ⟨_,hq⟩ := q
  exact ⟨_,.seq hp hq⟩
theorem append (extra : List A) (p : Can R s t) : Can R (s ++ extra) (t ++ extra) := by
  obtain ⟨_,hp⟩ := p
  exact ⟨_,untouched hp extra⟩
theorem undo (sym : ∀ a b, R a b → R b a) (p : Can R s t) : Can R t s := by
  obtain ⟨_,h⟩ := p
  induction h with
  | change p => exact change p.symm
  | fire h rest => exact one (sym _ _ h) rest
  | seq _ _ l r => exact seq r l
end Can

/-! ## Path normal form and the membership test

Both physical ends have the same capabilities. Read a path from either
chosen end. The two reserved segments l and r are already turned over,
the n central bodies are original. Each nonempty segment has an auxiliary
bond from the starting outside socket to a spare socket on its moving tip.
A one-body segment uses a local reservation instead of a nonlocal bond.
The opposite primary socket on the tip remains available for traversal.
-/
structure Line where
  l : Nat
  n : Nat
  r : Nat
  deriving DecidableEq

namespace Line
def size (p : Line) := p.l + p.n + p.r
def flip (p : Line) : Line := ⟨p.r,p.n,p.l⟩
def fromEnd (p : Line) (right : Bool) := if right then p.flip else p
def old (p : Line) (i : Nat) := p.l ≤ i ∧ i < p.l + p.n
def link (p : Line) (i j : Nat) := i+1 = j ∧ j < p.size
def freeLeft (p : Line) (i : Nat) := i = 0 ∧ i < p.size
def freeRight (p : Line) (i : Nat) := i+1 = p.size

/-- The primary chain has two boundary sockets. They are distinct as
sockets even on a singleton. An auxiliary bond can reserve one of them. -/
def ends (p : Line) : List (Nat × Bool) :=
  if p.size = 0 then [] else [(0,false),(p.size-1,true)]
theorem two_ends (p : Line) (nonempty : 0 < p.size) :
    p.ends.length = 2 ∧ p.ends.Nodup := by
  simp [ends,show p.size ≠ 0 by omega]

theorem oriented (p : Line) : p.flip.flip = p ∧ p.flip.size = p.size := by
  refine ⟨rfl,?_⟩
  simp only [size,flip]
  omega

/-- An endpoint may fuse if its holder is original. -/
def joinable (p : Line) := ∃ i, p.freeLeft i ∧ p.old i
theorem joinable_iff (p : Line) : p.joinable ↔ p.l = 0 ∧ 0 < p.n := by
  unfold joinable freeLeft old size
  constructor
  · rintro ⟨i,⟨a,b⟩,c,d⟩
    omega
  · intro h
    exact ⟨0,by omega⟩

/-- This is an existing physical bond, never an equality test on two
unrelated states. A tether joins the anchor to the current tip. -/
def tether (p : Line) (a t : Nat) := a = 0 ∧ t+1 = p.l
def ready (p : Line) := ∃ a t, p.tether a t ∧ p.freeRight t
theorem ready_iff (p : Line) :
    p.ready ↔ 0 < p.l ∧ p.n = 0 ∧ p.r = 0 := by
  unfold ready tether freeRight size
  constructor
  · rintro ⟨a,t,⟨ha,ht⟩,f⟩
    omega
  · intro h
    exact ⟨0,p.l-1,by omega⟩

/-- A first handoff is unary on the path, plus a blank. Later handoffs
need the tether and one forward primary link to an original, plus a blank. -/
def eligible (p : Line) (j : Nat) := p.old j ∧
  (p.freeLeft j ∨ ∃ a t, p.tether a t ∧ p.link t j)

theorem eligible_iff (p : Line) (j : Nat) :
    p.eligible j ↔ j = p.l ∧ 0 < p.n := by
  unfold eligible old freeLeft tether link size
  constructor
  · rintro ⟨⟨b,c⟩,⟨d,e⟩|⟨a,t,⟨d,e⟩,f,g⟩⟩ <;> omega
  · rintro ⟨d,e⟩
    refine ⟨by omega,?_⟩
    by_cases h : p.l = 0
    · exact .inl (by omega)
    · exact .inr ⟨0,p.l-1,by omega⟩

def advance (p : Line) : Line := ⟨p.l+1, p.n-1, p.r⟩
theorem local_rewire (p : Line) {j : Nat} (h : p.eligible j) :
    p.advance.size = p.size ∧
    p.advance.tether 0 j ∧
    (∀ a t, p.tether a t → p.link t j ∧ p.advance.tether a j) ∧
    (∀ i, p.advance.old i ↔ p.old i ∧ i ≠ j) ∧
    (∀ a t, p.advance.flip.tether a t ↔ p.flip.tether a t) := by
  obtain ⟨hj,hn⟩ := (eligible_iff _ _).mp h
  simp only [advance,tether,size,link,old,flip]
  refine ⟨by omega, by simp [hj], ?_, ?_, ?_⟩
  · intro a t g
    omega
  · intro i
    omega
  · intro a t
    trivial

/-- A reservation can retreat at its own tip. The previous primary link
identifies the predecessor unless the tether is the local reservation. -/
theorem local_retreat (p : Line) (a t : Nat) (h : p.tether a t) :
    ∃ q : Line, q.eligible t ∧ q.advance = p ∧
      (a = t ∨ ∃ u, p.link u t ∧ q.tether a u) := by
  obtain ⟨ha,ht⟩ := h
  let q : Line := ⟨t,p.n+1,p.r⟩
  refine ⟨q, (eligible_iff _ _).mpr ⟨rfl,by simp [q]⟩, ?_, ?_⟩
  · simp [advance,q,ht]
  · by_cases eq : a = t
    · exact .inl eq
    · refine .inr ⟨t-1,?_⟩
      simp only [link,size,tether,q]
      omega

/-- Concatenation does not grow either reserved segment. -/
def concat (p q : Line) : Line := ⟨p.l,p.n + q.n,q.r⟩
theorem seam (p q : Line) (hp : p.flip.joinable) (hq : q.joinable) :
    (p.concat q).size = p.size + q.size ∧
    (p.concat q).link (p.size-1) p.size ∧
    (∀ i, i < p.size → ((p.concat q).old i ↔ p.old i)) ∧
    (∀ j, (p.concat q).old (p.size+j) ↔ q.old j) ∧
    (∀ a t, (p.concat q).tether a t ↔ p.tether a t) ∧
    (∀ a t, (p.concat q).flip.tether a t ↔ q.flip.tether a t) := by
  rw [joinable_iff] at hp hq
  simp only [concat,flip,link,old,size,tether] at hp hq ⊢
  refine ⟨by omega,by omega,?_,?_,fun _ _ => True.intro,fun _ _ => True.intro⟩
  · intro i hi
    omega
  · intro j
    omega

/-- Two opposite tips can meet and block. Neither may issue a flag. -/
theorem opposition (p : Line) (l : 0 < p.l) (r : 0 < p.r) :
    ¬p.ready ∧ ¬p.flip.ready := by
  simp only [ready_iff,flip]
  omega

/-- The primary links give an actual walk from the anchor to the tip.
The proof never jumps across an empty socket. -/
inductive Walk (p : Line) : Nat → Nat → Prop
  | here (i : Nat) (h : i < p.size) : Walk p i i
  | step {i j k : Nat} : Walk p i j → p.link j k → Walk p i k

theorem witnessed (p : Line) (a t : Nat) (h : p.tether a t) :
    Walk p a t ∧ ∀ i, i ≤ t → ¬p.old i := by
  obtain ⟨ha,ht⟩ := h
  have chain (j : Nat) (hj : j < p.size) : Walk p 0 j := by
    induction j with
    | zero => exact .here _ hj
    | succ j ih => exact .step (ih (by omega)) ⟨rfl,hj⟩
  subst a
  refine ⟨chain t (by unfold size; omega),?_⟩
  intro i hi
  unfold old
  omega
end Line

/-! ## Reversible generated components

Line reversal is a change of coordinates. In particular joining two
presentations by their right and left sockets covers every choice of ends.
Joining two unreserved ends of the SAME original path makes an unmarked
cycle. This possibility must be included because the fusion guard cannot
ask whether the two ports lie on different paths. -/
inductive Piece where
  | path (p : Line)
  | cold (n : Nat)
  | ring (n : Nat)
  | blank
  | retired
  deriving DecidableEq
open Piece

inductive Edit : Table Piece
  | view (p : Line) : Edit [path p] [path p.flip]
  | fuse (p q : Line) (hp : p.flip.joinable) (hq : q.joinable) :
      Edit [path p,path q] [path (p.concat q)]
  | loop (p : Line) (hp : p.joinable) (hq : p.flip.joinable) :
      Edit [path p] [cold p.size]
  | move (p : Line) (j : Nat) (ok : p.eligible j) :
      Edit [path p,blank] [path p.advance,retired]
  | close (p : Line) (ok : p.ready) : Edit [path p] [ring p.size]

def contact (x y : List Piece) := Edit x y ∨ Edit y x
def singleton := path ⟨0,1,0⟩
def seed (n m : Nat) := List.replicate n singleton ++ List.replicate m blank

theorem reversible {s t : List Piece} (p : Can contact s t) :
    Can contact t s := Can.undo (fun _ _ h => h.symm) p

theorem certified_close (p : Line) (h : p.ready) :
    ∃ a t, p.tether a t ∧ p.Walk a t ∧ p.freeRight t ∧
      (∀ i, i < p.size → ¬p.old i) ∧ p.l = p.size := by
  obtain ⟨a,t,ht,he⟩ := h
  obtain ⟨hw,hp⟩ := p.witnessed a t ht
  refine ⟨a,t,ht,hw,he,fun i hi => hp i ?_,?_⟩
  · unfold Line.freeRight at he
    omega
  · unfold Line.freeRight at he
    exact ht.2.symm.trans he

/-- Only conversion of an already incident tether produces a marker.
No two-body matching of endpoint labels can substitute for that edge. -/
theorem only_seal {x y : List Piece} {n : Nat} (h : contact x y) (f : ring n ∈ y) :
    ∃ p, x = [path p] ∧ y = [ring p.size] ∧ p.ready ∧ p.size = n := by
  rcases h with e|e
  · cases e <;> simp at f
    case close p ok => exact ⟨p,rfl,rfl,ok,f.symm⟩
  · cases e <;> simp at f

/-! ## Conservation, including concurrent fronts and reverse contacts -/
inductive Gauge where | places | oldStock | newStock
open Gauge
def cost : Gauge → Piece → Nat
  | places, path p => p.size
  | places, cold n | places, ring n => n
  | oldStock, path p => p.n
  | oldStock, cold n => n
  | oldStock, retired => 1
  | newStock, path p => p.l + p.r
  | newStock, ring n => n
  | newStock, blank => 1
  | _, _ => 0

def count (g : Gauge) (w : List Piece) := (w.map (cost g)).sum
theorem count_append (g : Gauge) (s t : List Piece) :
    count g (s ++ t) = count g s + count g t := by simp [count]

theorem budget {x y : List Piece} (g : Gauge) (h : Edit x y) :
    count g x = count g y := by
  cases h with
  | view p =>
    cases g <;> simp [count,cost,Line.flip,Line.size] <;> omega
  | fuse p q hp hq =>
    rw [Line.joinable_iff] at hp hq
    simp only [Line.flip] at hp
    cases g <;> simp [count,cost,Line.concat,Line.size] <;> omega
  | loop p hp hq =>
    rw [Line.joinable_iff] at hp hq
    simp only [Line.flip] at hq
    cases g <;> simp [count,cost,Line.size] <;> omega
  | move p j ok =>
    rw [Line.eligible_iff] at ok
    cases g <;> simp [count,cost,Line.advance,Line.size] <;> omega
  | close p ok =>
    rw [Line.ready_iff] at ok
    cases g <;> simp [count,cost,Line.size] <;> omega

theorem count_perm (g : Gauge) {s t : List Piece} (p : s.Perm t) :
    count g s = count g t := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [count] at ih ⊢; omega
  | swap => simp [count]; omega
  | trans _ _ l r => exact l.trans r

theorem conserved (g : Gauge) {s t : List Piece} (h : Can contact s t) :
    count g s = count g t := by
  obtain ⟨_,log⟩ := h
  induction log with
  | change p => exact count_perm g p
  | fire e rest =>
    rw [count_append,count_append]
    rcases e with e|e
    · rw [budget g e]
    · rw [budget g e]
  | seq _ _ l r => exact l.trans r

/-! ## Constructive generation for arbitrary size -/
theorem assembled (n : Nat) :
    Can contact (List.replicate (n+1) singleton) [path ⟨0,n+1,0⟩] := by
  induction n with
  | zero => exact Can.refl _
  | succ n ih =>
    rw [List.replicate_succ']
    refine Can.seq (ih.append [singleton]) ?_
    exact Can.one (R := contact) (.inl (Edit.fuse ⟨0,n+1,0⟩ ⟨0,1,0⟩
      ((Line.joinable_iff _).mpr ⟨rfl,Nat.succ_pos _⟩)
      ((Line.joinable_iff _).mpr ⟨rfl,Nat.succ_pos _⟩))) []

theorem sweep (l n r : Nat) :
    Can contact (path ⟨l,n,r⟩ :: List.replicate n blank)
      (path ⟨l+n,0,r⟩ :: List.replicate n retired) := by
  induction n generalizing l with
  | zero => exact Can.refl _
  | succ n ih =>
    have act : Edit [path ⟨l,n+1,r⟩,blank] [path ⟨l+1,n,r⟩,retired] :=
      Edit.move ⟨l,n+1,r⟩ l ((Line.eligible_iff _ _).mpr ⟨rfl,Nat.succ_pos _⟩)
    rw [List.replicate_succ]
    refine Can.seq (Can.one (R := contact) (.inl act) (List.replicate n blank)) ?_
    have pm : (retired :: List.replicate n blank).Perm
        (List.replicate n blank ++ [retired]) := by
      simpa using (List.perm_middle (a := retired) (l₁ := List.replicate n blank) (l₂ := [])).symm
    refine Can.seq (Can.change (pm.cons (path ⟨l+1,n,r⟩))) ?_
    have tail := (ih (l+1)).append [retired]
    rw [show l+1+n = l+(n+1) by omega] at tail
    rw [List.replicate_succ']
    exact tail

theorem finish (n : Nat) (pos : 0 < n) :
    Can contact (path ⟨0,n,0⟩ :: List.replicate n blank)
      (ring n :: List.replicate n retired) := by
  have a := sweep 0 n 0
  rw [Nat.zero_add] at a
  have ok : (Line.mk n 0 0).ready := (Line.ready_iff _).mpr ⟨pos,rfl,rfl⟩
  have e : Edit [path ⟨n,0,0⟩] [ring n] := Edit.close _ ok
  exact a.seq (Can.one (R := contact) (.inl e) (List.replicate n retired))

theorem arbitrary_size (n : Nat) (pos : 0 < n) :
    Can contact (seed n n) (ring n :: List.replicate n retired) := by
  cases n with
  | zero => omega
  | succ n =>
    exact ((assembled n).append (List.replicate (n+1) blank)).seq (finish _ pos)

theorem reverse_construction (n : Nat) (pos : 0 < n) :
    Can contact (ring n :: List.replicate n retired) (seed n n) :=
  reversible (arbitrary_size n pos)

/-! ## Arbitrary end choices and competing histories -/

theorem orient (p : Line) (reverse : Bool) :
    Can contact [path p] [path (p.fromEnd reverse)] := by
  cases reverse
  · exact Can.refl _
  · exact Can.one (R := contact) (.inl (Edit.view p)) []

theorem arbitrary_ends (p q : Line) (a b : Bool)
    (hp : (p.fromEnd a).flip.joinable) (hq : (q.fromEnd b).joinable) :
    Can contact [path p,path q] [path ((p.fromEnd a).concat (q.fromEnd b))] := by
  refine Can.seq ((orient p a).append [path q]) ?_
  refine Can.seq (Can.change (List.Perm.swap (path q) (path (p.fromEnd a)) [])) ?_
  refine Can.seq ((orient q b).append [path (p.fromEnd a)]) ?_
  refine Can.seq (Can.change (List.Perm.swap (path (p.fromEnd a)) (path (q.fromEnd b)) [])) ?_
  exact Can.one (R := contact) (.inl (Edit.fuse _ _ hp hq)) []

/-- The inverse of fusion can cut ANY primary link with two original
holders. Nothing marks which such link was most recently inserted. -/
theorem arbitrary_cut (p : Line) (i j : Nat) (bond : p.link i j)
    (hi : p.old i) (hj : p.old j) :
    ∃ a b : Line, p = a.concat b ∧ a.size = j ∧
      contact [path p] [path a,path b] := by
  unfold Line.old at hi hj
  unfold Line.link at bond
  let a := Line.mk p.l (j-p.l) 0
  let b := Line.mk 0 (p.l+p.n-j) p.r
  have e : a.concat b = p := by
    simp only [a,b,Line.concat]
    rw [show j-p.l+(p.l+p.n-j) = p.n by omega]
  have left : a.flip.joinable := (Line.joinable_iff _).mpr ⟨rfl,by
    simp only [a,Line.flip]
    omega⟩
  have right : b.joinable := (Line.joinable_iff _).mpr ⟨rfl,by
    simp only [b]
    omega⟩
  have step := Edit.fuse a b left right
  rw [e] at step
  exact ⟨a,b,e.symm,by simp only [a,Line.size]; omega, .inr step⟩

/-- This is a sufficient supply of raw and retired bodies for each line.
All are separate tokens, available to any contact. -/
def supplied (p : Line) :=
  path p :: (List.replicate p.n blank ++ List.replicate (p.l+p.r) retired)

theorem front_step (l n r : Nat) :
    Can contact (supplied ⟨l,n+1,r⟩) (supplied ⟨l+1,n,r⟩) := by
  have act : Edit [path ⟨l,n+1,r⟩,blank] [path ⟨l+1,n,r⟩,retired] :=
    Edit.move ⟨l,n+1,r⟩ l ((Line.eligible_iff _ _).mpr ⟨rfl,Nat.succ_pos _⟩)
  simp only [supplied, List.replicate_succ, List.cons_append]
  refine Can.seq (Can.one (R := contact) (.inl act)
    (List.replicate n blank ++ List.replicate (l+r) retired)) ?_
  rw [show l+1+r = (l+r)+1 by omega,List.replicate_succ]
  exact Can.change (.cons _ (List.perm_middle (a := retired)
    (l₁ := List.replicate n blank) (l₂ := List.replicate (l+r) retired)).symm)

theorem unwind (l n r : Nat) :
    Can contact (supplied ⟨l,n,r⟩) (supplied ⟨0,l+n,r⟩) := by
  induction l generalizing n with
  | zero => rw [Nat.zero_add]; exact Can.refl _
  | succ l ih =>
    rw [show l+1+n = l+(n+1) by omega]
    exact (reversible (front_step l n r)).seq (ih (n+1))

theorem reset (p : Line) :
    Can contact (supplied p) (path ⟨0,p.size,0⟩ :: List.replicate p.size blank) := by
  refine Can.seq (unwind p.l p.n p.r) ?_
  have turn : Can contact (supplied ⟨0,p.l+p.n,p.r⟩) (supplied ⟨p.r,p.l+p.n,0⟩) := by
    simp only [supplied,Nat.zero_add,Nat.add_zero]
    exact Can.one (R := contact) (.inl (Edit.view _)) _
  refine turn.seq ?_
  have e := unwind p.r (p.l+p.n) 0
  rw [show p.r+(p.l+p.n) = p.size by unfold Line.size; omega] at e
  simpa [supplied] using e

/-- All normal forms, including competing probes, can be generated
from singletons, and all have a certified completion. -/
theorem generated_and_completable (p : Line) (pos : 0 < p.size) :
    Can contact (seed p.size p.size) (supplied p) ∧
    Can contact (supplied p) (ring p.size :: List.replicate p.size retired) := by
  have endgame := (reset p).seq (finish _ pos)
  exact ⟨(arbitrary_size _ pos).seq (reversible endgame), endgame⟩

/-! ## Scope of the flag and the role of incidence -/

def pending : Piece → Nat
  | path p => p.n
  | cold n => n
  | _ => 0

theorem pending_le (a : Piece) : pending a ≤ cost places a := by
  cases a <;> simp [pending,cost,Line.size] <;> omega

theorem single_bound {s : List Piece} {a : Piece} (h : a ∈ s) :
    cost places a ≤ count places s := by
  obtain ⟨p,t,rfl⟩ := List.mem_iff_append.mp h
  rw [count_append]
  have e : count places (a :: t) = cost places a + count places t := by simp [count]
  rw [e]
  omega

theorem initial_count (n m : Nat) : count places (seed n m) = n := by
  have zero : count places (List.replicate m blank) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [count,List.replicate_succ,List.map_cons,List.sum_cons,cost] at ih ⊢
      omega
  unfold seed
  rw [count_append,zero,Nat.add_zero]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count,List.replicate_succ,List.map_cons,List.sum_cons,singleton,
      cost,Line.size] at ih ⊢
    omega

/-- Knowing that the observed ring exhausts all original places suffices.
That premise belongs to an external scope claim, not the local test. -/
theorem scope {n m k : Nat} {t : List Piece} (h : Can contact (seed n m) t)
    (flag : ring k ∈ t) :
    k ≤ n ∧ (k = n → ∀ a ∈ t, pending a = 0) := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp flag
  have budget' := conserved places h
  have e : count places (ring k :: q) = k + count places q := by simp [count,cost]
  rw [initial_count,count_append,e] at budget'
  refine ⟨by omega,?_⟩
  intro eq a ha
  have bound := pending_le a
  rcases List.mem_append.mp ha with hp|ht
  · have := single_bound hp
    omega
  · rcases List.mem_cons.mp ht with hf|hq
    · subst a
      rfl
    · have := single_bound hq
      omega

/-- An actual untouched singleton and its own blank suffice to defeat
global inference for the very same successful event log. -/
theorem wrong_global (n : Nat) (pos : 0 < n) :
    ∃ log t, History contact (seed n n) log (ring n :: List.replicate n retired) ∧
      History contact (seed (n+1) (n+1)) log t ∧ ring n ∈ t ∧
      ∃ a ∈ t, pending a = 1 := by
  obtain ⟨log,h⟩ := arbitrary_size n pos
  let extra := [singleton,blank]
  have perm : (seed (n+1) (n+1)).Perm (seed n n ++ extra) := by
    unfold seed extra
    rw [List.replicate_succ',List.replicate_succ']
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact List.Perm.append_left _ (List.perm_middle.symm)
  have lifted := untouched h extra
  refine ⟨log,_,h,History.seq (History.change perm) lifted,?_,?_⟩
  · exact List.mem_append_left _ (by simp)
  · exact ⟨singleton,List.mem_append_right _ (by simp [extra]),rfl⟩

/-- A local rule that sees only the states of its prospective endpoint
pair cannot guarantee the endpoints belong to the same copy. The Bool is
an observer's copy tag and is not available to the rule. -/
theorem duplicate_endpoints {B : Type} (allow : B → B → Prop) (a b : B)
    (h : allow a b) :
    ∃ x y : Bool × B, x.1 ≠ y.1 ∧ allow x.2 y.2 ∧ x.2 = a ∧ y.2 = b :=
  ⟨(false,a),(true,b),by simp,h,rfl,rfl⟩

/-- A traversal edge in a disjoint union is witnessed by its actual
incidence. Copy positions here formalize the observer's disjoint union. -/
def incident (W : List Line) (a t : Nat × Nat) : Prop :=
  ∃ i p, W[i]? = some p ∧ a.1 = i ∧ t.1 = i ∧ Line.tether p a.2 t.2

theorem no_cross_close (W : List Line) (a t : Nat × Nat) (h : incident W a t)
    (openTip : ∃ q, W[t.1]? = some q ∧ Line.freeRight q t.2) :
    a.1 = t.1 ∧ ∃ p, W[a.1]? = some p ∧ p.Walk a.2 t.2 ∧
      ∀ i, i < p.size → ¬p.old i := by
  obtain ⟨i,p,hp,ha,ht,edge⟩ := h
  obtain ⟨q,hq,op⟩ := openTip
  rw [ht,hp] at hq
  cases hq
  obtain ⟨walk,checked⟩ := p.witnessed a.2 t.2 edge
  refine ⟨ha.trans ht.symm,p,ha.symm ▸ hp,walk,?_⟩
  intro j hj
  exact checked j (by unfold Line.freeRight at op; omega)

/-- Stronger than the pointwise duplicate-label argument. Replay the
entire finite preparation twice and exhibit a legal final contact consuming
one participant from each copy. The remaining bags u and v record exactly
what each copy surrendered. -/
theorem cross_replay {s t out : List A} {log : List (Event A)} {a b : A}
    (h : History R s log t) (ha : a ∈ t) (hb : b ∈ t)
    (pair : R [a,b] out) :
    ∃ u v, t.Perm (a::u) ∧ t.Perm (b::v) ∧
      History R (s ++ s) ((log ++ log) ++ [([a,b],out)]) (out ++ (u ++ v)) := by
  have pick (x : A) (hx : x ∈ t) : ∃ rest, t.Perm (x::rest) := by
    obtain ⟨l,r,he⟩ := List.mem_iff_append.mp hx
    rw [he]
    exact ⟨_,List.perm_middle⟩
  obtain ⟨u,hu⟩ := pick a ha
  obtain ⟨v,hv⟩ := pick b hb
  have swap : History R (t ++ s) [] (s ++ t) := .change List.perm_append_comm
  have twice : History R (s ++ s) (log ++ log) (t ++ t) :=
    .seq (untouched h s) (.seq swap (untouched h t))
  have selected : (t ++ t).Perm ([a,b] ++ (u ++ v)) := by
    refine (hu.append hv).trans ?_
    exact List.Perm.cons a (List.perm_middle (l₁ := u) (l₂ := v))
  exact ⟨u,v,hu,hv,.seq twice (.seq (.change selected) (.fire pair (u ++ v)))⟩

/-- Every observed marker absent initially has a closing event in its
actual log. This includes histories with arbitrary backtracking, multiple
concurrent segments, fusions, cuts and changes of presentation. -/
theorem provenance {s t : List Piece} {log : List (Event Piece)} {k : Nat}
    (h : History contact s log t) (absent : ring k ∉ s) (seen : ring k ∈ t) :
    ∃ p : Line, ([path p],[ring k]) ∈ log ∧ p.ready ∧ p.size = k := by
  induction h with
  | change p => exact False.elim (absent (p.mem_iff.mpr seen))
  | @fire x y e rest =>
    rcases List.mem_append.mp seen with m|m
    · obtain ⟨p,hx,hy,ok,n⟩ := only_seal e m
      rw [n] at hy
      exact ⟨p,by simp [hx,hy],ok,n⟩
    · exact False.elim (absent (List.mem_append_right _ m))
  | @seq s u t l r _ _ ih₁ ih₂ =>
    by_cases hu : ring k ∈ u
    · obtain ⟨p,m,ok,n⟩ := ih₁ absent hu
      exact ⟨p,List.mem_append_left _ m,ok,n⟩
    · obtain ⟨p,m,ok,n⟩ := ih₂ hu seen
      exact ⟨p,List.mem_append_right _ m,ok,n⟩

theorem generated_witness {n m k : Nat} {t : List Piece} {log : List (Event Piece)}
    (h : History contact (seed n m) log t) (seen : ring k ∈ t) :
    ∃ (p : Line) (a j : Nat), ([path p],[ring k]) ∈ log ∧ p.size = k ∧
      p.tether a j ∧ p.Walk a j ∧ p.freeRight j ∧ ∀ i, i < k → ¬p.old i := by
  have absent : ring k ∉ seed n m := by simp [seed,singleton,List.mem_replicate]
  obtain ⟨p,ev,ok,sz⟩ := provenance h absent seen
  obtain ⟨a,j,edge,tr,tip,allNew,_⟩ := certified_close p ok
  exact ⟨p,a,j,ev,sz,edge,tr,tip,by rw [← sz]; exact allNew⟩

/-! ## Sharp resource bound for an arbitrary component -/
theorem material_count (n m : Nat) : count newStock (seed n m) = m := by
  have zero : count newStock (List.replicate n singleton) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [count,List.replicate_succ,List.map_cons,List.sum_cons,singleton,cost] at ih ⊢
      omega
  unfold seed
  rw [count_append,zero,Nat.zero_add]
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [count,List.replicate_succ,List.map_cons,List.sum_cons,cost] at ih ⊢
    omega

theorem paid {n m k : Nat} {t : List Piece} (h : Can contact (seed n m) t)
    (flag : ring k ∈ t) : k ≤ m := by
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp flag
  have eq := conserved newStock h
  have e : count newStock (ring k :: q) = k + count newStock q := by simp [count,cost]
  rw [material_count,count_append,e] at eq
  omega

theorem rep_sum (a b : Nat) (x : Piece) :
    List.replicate (a+b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem split_supply (k n m : Nat) :
    (seed (k+n) (k+m)).Perm (seed k k ++ seed n m) := by
  unfold seed
  rw [rep_sum k n,rep_sum k m]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem build_partial (k n m : Nat) (pos : 0 < k) :
    Can contact (seed (k+n) (k+m))
      ((ring k :: List.replicate k retired) ++ seed n m) :=
  (Can.change (split_supply k n m)).seq ((arbitrary_size k pos).append (seed n m))

theorem feasible (n m k : Nat) :
    (∃ t, Can contact (seed n m) t ∧ ring k ∈ t) ↔ 0 < k ∧ k ≤ n ∧ k ≤ m := by
  constructor
  · rintro ⟨t,h,f⟩
    refine ⟨?_,(scope h f).1,paid h f⟩
    obtain ⟨_,log⟩ := h
    obtain ⟨p,_,j,_,e,_,_,g,_⟩ := generated_witness log f
    unfold Line.freeRight at g
    omega
  · rintro ⟨pos,hn,hm⟩
    have h := build_partial k (n-k) (m-k) pos
    rw [Nat.add_sub_of_le hn,Nat.add_sub_of_le hm] at h
    exact ⟨_,h,List.mem_append_left _ (by simp)⟩

/-- For every feasible k, the flag entails turnover of every original
in every reachable state precisely when the marked component spans n. -/
theorem global_boundary (n m k : Nat) (pos : 0 < k) (hn : k ≤ n) (hm : k ≤ m) :
    (∀ t, Can contact (seed n m) t → ring k ∈ t → ∀ a ∈ t, pending a = 0) ↔ k = n := by
  constructor
  · intro all
    by_cases full : k = n
    · exact full
    have h := build_partial k (n-k) (m-k) pos
    rw [Nat.add_sub_of_le hn,Nat.add_sub_of_le hm] at h
    have witness : singleton ∈ seed (n-k) (m-k) :=
      List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
    have bad := all _ h (List.mem_append_left _ (by simp)) singleton
      (List.mem_append_right _ witness)
    contradiction
  · exact fun eq _ h f => (scope h f).2 eq

def genuine : Piece → Prop
  | path p => 0 < p.size
  | ring n | cold n => 0 < n
  | _ => True
def regular (s : List Piece) := ∀ a ∈ s, genuine a

theorem regular_edit {s t : List Piece} (h : Edit s t) : regular s ↔ regular t := by
  cases h with
  | view p => simp [regular,genuine,(p.oriented).2]
  | fuse p q a b =>
    rw [Line.joinable_iff] at a b
    simp only [Line.flip] at a
    simp [regular,genuine,Line.size,Line.concat]
    omega
  | loop p _ _ => simp [regular,genuine]
  | move p i ok =>
    have e := (p.local_rewire ok).1
    simp [regular,genuine,e]
  | close p _ => simp [regular,genuine]

theorem regular_history {s t : List Piece} {log : List (Event Piece)}
    (h : History contact s log t) : regular s ↔ regular t := by
  induction h with
  | change p =>
    exact ⟨fun r a ha => r a (p.mem_iff.mpr ha), fun r a ha => r a (p.mem_iff.mp ha)⟩
  | @fire x y e rest =>
    have a : regular x ↔ regular y := e.elim regular_edit (fun h => (regular_edit h).symm)
    unfold regular at a ⊢
    simp only [List.forall_mem_append,a]
  | seq _ _ l r => exact l.trans r

theorem all_open_ends {n m : Nat} {t : List Piece} (h : Can contact (seed n m) t)
    (p : Line) (hp : path p ∈ t) : p.ends.length = 2 ∧ p.ends.Nodup := by
  obtain ⟨_,log⟩ := h
  have base : regular (seed n m) := by
    simp only [regular,seed,List.forall_mem_append,List.forall_mem_replicate]
    exact ⟨.inr (by decide : 0 < 1),.inr True.intro⟩
  exact p.two_ends ((regular_history log).mp base _ hp)

#print axioms untouched
#print axioms spectator
#print axioms no_global
#print axioms cross_replay
#print axioms all_open_ends
#print axioms Line.local_rewire
#print axioms Line.local_retreat
#print axioms Line.seam
#print axioms Line.opposition
#print axioms arbitrary_ends
#print axioms arbitrary_cut
#print axioms generated_witness
#print axioms no_cross_close
#print axioms conserved
#print axioms arbitrary_size
#print axioms reverse_construction
#print axioms generated_and_completable
#print axioms wrong_global
#print axioms feasible
#print axioms global_boundary
end ReturnHome.Boundary
