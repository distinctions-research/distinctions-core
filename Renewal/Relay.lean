module

public import Std

@[expose] public section

/-!
Relay.lean
Local and finite-path proofs for the two-slot exchange service.

A Site records its two ordered binary statuses. A Role chooses the active slot
at each end, false for the first and true for the second. Odd edges exchange
the active slots. Opposite active slots exchange the passive slots and operate
ordinary cargo. The service never reads the proof labels.
-/
namespace Relay

structure Site where
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

def Site.get (u : Site) (i : Bool) := if i then u.b else u.a
def Site.put (u : Site) (i b : Bool) : Site :=
  if i then ⟨u.a,b⟩ else ⟨b,u.b⟩

def Site.count (u : Site) := u.a.toNat + u.b.toNat
def Site.flip (u : Site) : Site := ⟨!u.a,!u.b⟩
def ordered (i a b : Bool) : Site := if i then ⟨b,a⟩ else ⟨a,b⟩

structure Role where
  i : Bool
  j : Bool
  deriving DecidableEq, Repr

def fires (r : Role) (x y : Site) := (x.get r.i) ^^ (y.get r.j)
def supplied (x y : Site) : Prop := x.count + y.count = 2

/-- Service on the ordered slots, first coordinate chooses the source sign. -/
def serve (s : Bool) (r : Role) (x y : Site) : Site × Site :=
  let l := if s then y.get r.j else x.get r.i
  let p := if fires r x y then y.get (!r.j) else x.get (!r.i)
  let t := if s then x.get r.i else y.get r.j
  let q := if fires r x y then x.get (!r.i) else y.get (!r.j)
  (ordered r.i l p, ordered r.j t q)

variable {s : Bool} {r : Role} {x y z x' : Site}

theorem ordered_active (i a b : Bool) : (ordered i a b).get i = a := by
  cases i <;> rfl

theorem ordered_passive (i a b : Bool) : (ordered i a b).get (!i) = b := by
  cases i <;> rfl

theorem ordered_both (i : Bool) (u : Site) :
    ordered i (u.get i) (u.get (!i)) = u := by
  cases i <;> rfl

theorem ordered_unique (i : Bool) (u v : Site)
    (ha : u.get i = v.get i) (hp : u.get (!i) = v.get (!i)) : u = v := by
  calc
    u = ordered i (u.get i) (u.get (!i)) := (ordered_both i u).symm
    _ = v := by rw [ha,hp,ordered_both]

theorem firing_fixed (s : Bool) (r : Role) (x y : Site) :
    fires r (serve s r x y).1 (serve s r x y).2 = fires r x y := by
  simp only [fires,serve,ordered_active]
  cases s <;> cases x.get r.i <;> cases y.get r.j <;> rfl

theorem service_involution (s : Bool) (r : Role) (x y : Site) :
    serve s r (serve s r x y).1 (serve s r x y).2 = (x,y) := by
  generalize h : serve s r x y = v
  unfold serve
  have h' := firing_fixed s r x y
  rw [h] at h'
  rw [h',←h]
  simp only [serve,ordered_active,ordered_passive]
  cases s <;> cases hf : fires r x y <;> simp [ordered_both]

theorem ordered_count (i a b : Bool) : (ordered i a b).count = a.toNat + b.toNat := by
  cases i <;> cases a <;> cases b <;> rfl

theorem count_order (u : Site) (i : Bool) :
    u.count = (u.get i).toNat + (u.get (!i)).toNat := by
  rw [←ordered_count i, ordered_both]

theorem conserve (s : Bool) (r : Role) (x y : Site) :
    (serve s r x y).1.count + (serve s r x y).2.count = x.count + y.count := by
  simp only [serve,ordered_count]
  rw [count_order x r.i,count_order y r.j]
  cases s <;> cases h : fires r x y <;> simp <;> omega

theorem even_fixed (r : Role) (x y : Site) :
    (serve false r x y).2.get r.j = y.get r.j := by
  simp only [serve,ordered_active]; rfl

/-- A change on the right of an even edge requires both opposed pairs. -/
theorem even_changes_iff (r : Role) (x y : Site) :
    (serve false r x y).2 ≠ y ↔
      fires r x y = true ∧ x.get (!r.i) ≠ y.get (!r.j) := by
  have h : (serve false r x y).2 = y ↔
      (serve false r x y).2.get (!r.j) = y.get (!r.j) :=
    ⟨fun e => by rw [e], ordered_unique r.j _ _ (even_fixed r x y)⟩
  rw [ne_eq, h]
  simp only [serve,ordered_passive]
  cases fires r x y <;> simp

theorem even_change_supply (r : Role) (x y : Site)
    (h : (serve false r x y).2 ≠ y) : supplied x y := by
  obtain ⟨ha,hp⟩ := (even_changes_iff r x y).mp h
  unfold supplied
  rw [count_order x r.i, count_order y r.j]
  unfold fires at ha
  cases h1 : x.get r.i <;> cases h2 : y.get r.j <;>
    cases h3 : x.get (!r.i) <;> cases h4 : y.get (!r.j) <;> simp_all

theorem first_passage (r : Role) (x x' y : Site)
    (h : (serve false r x y).2 ≠ (serve false r x' y).2) :
    supplied x y ∨ supplied x' y := by
  by_cases k : (serve false r x y).2 = y
  · exact Or.inr (even_change_supply r x' y (fun eq => h (k.trans eq.symm)))
  · exact Or.inl (even_change_supply r x y k)

theorem first_slot_shared (r : Role) (x x' y : Site) :
    (serve false r x y).2.get r.j = (serve false r x' y).2.get r.j :=
  (even_fixed r x y).trans (even_fixed r x' y).symm

theorem other_slot_differs (r : Role) (x x' y : Site)
    (h : (serve false r x y).2 ≠ (serve false r x' y).2) :
    (serve false r x y).2.get (!r.j) ≠ (serve false r x' y).2.get (!r.j) :=
  fun eq => h (ordered_unique r.j _ _ (first_slot_shared r x x' y) eq)

theorem different_firing (u v z : Site) (a b : Bool)
    (h : u.get a ≠ v.get a) :
    fires ⟨a,b⟩ u z ≠ fires ⟨a,b⟩ v z := by
  simp only [fires]
  cases h1 : u.get a <;> cases h2 : v.get a <;> cases z.get b <;> simp_all

/-- Independent of both the next sign and the next choice on the farther side. -/
theorem branch (r : Role) (x x' y z : Site) (k : Bool)
    (h : (serve false r x y).2 ≠ (serve false r x' y).2) :
    fires ⟨!r.j,k⟩ (serve false r x y).2 z ≠
    fires ⟨!r.j,k⟩ (serve false r x' y).2 z :=
  different_firing _ _ _ _ _ (other_slot_differs r x x' y h)


/-! On an even complementary edge the two active roles may be chosen so that
the other pair trades opposite bits. This edits either specified slot. -/

def partner (x y : Site) (i : Bool) : Bool := x.get i == y.a

theorem complementary (x y : Site) (i : Bool) (h : supplied x y) :
    (y.get (partner x y i) = !(x.get i)) ∧
    (y.get (!(partner x y i)) = !(x.get (!i))) := by
  unfold supplied at h
  revert h
  rcases x with ⟨xa,xb⟩
  rcases y with ⟨ya,yb⟩
  cases xa <;> cases xb <;> cases ya <;> cases yb <;> cases i <;>
    decide +revert

theorem opposite_launch (x y : Site) (i : Bool) (h : supplied x y) :
    fires ⟨i,partner x y i⟩ x y = true ∧
    (serve false ⟨i,partner x y i⟩ x y).1 = x.put (!i) (!(x.get (!i))) := by
  obtain ⟨ha,hp⟩ := complementary x y i h
  have active : fires ⟨i,partner x y i⟩ x y = true := by
    unfold fires
    simp only [ha]; cases x.get i <;> rfl
  refine ⟨active,?_⟩
  simp only [serve,active,hp]
  cases i <;> rfl

theorem supply_iff (x y : Site) :
    supplied x y ↔ ∃ r, (serve false r x y).2 ≠ y := by
  constructor
  · intro h
    refine ⟨⟨false,partner x y false⟩,(even_changes_iff _ _ _).mpr ?_⟩
    refine ⟨(opposite_launch x y false h).1,?_⟩
    have e := (complementary x y false h).2
    change x.get (!false) ≠ y.get (!(partner x y false))
    rw [e]
    cases x.get (!false) <;> decide
  · rintro ⟨q,k⟩
    exact even_change_supply q x y k

/-- No need to spend a call when the slot already holds its required bit. -/
def adjust (x y : Site) (i target : Bool) : Site × Site :=
  if x.get (!i) == target then (x,y)
  else serve false ⟨i,partner x y i⟩ x y

theorem adjust_head (x y : Site) (i target : Bool) (h : supplied x y) :
    (adjust x y i target).1 = x.put (!i) target := by
  unfold adjust
  split
  next hh =>
    rw [show target = x.get (!i) from (beq_iff_eq.mp hh).symm]
    cases i <;> rfl
  next hh =>
    rw [(opposite_launch x y i h).2]
    have eq : (!(x.get (!i))) = target := by
      cases k : x.get (!i) <;> cases target <;> simp_all
    rw [eq]

theorem adjust_supply (x y : Site) (i target : Bool) (h : supplied x y) :
    supplied (adjust x y i target).1 (adjust x y i target).2 := by
  unfold adjust
  split
  · exact h
  · unfold supplied
    rw [conserve]
    exact h

theorem odd_exchange (x y : Site) (h : x ≠ y) :
    ∃ r, serve true r x y = (y,x) := by
  have diff : ∃ i, x.get i ≠ y.get i := by
    by_cases eq : x.get false = y.get false
    · exact ⟨true,fun e => h (ordered_unique false _ _ eq e)⟩
    · exact ⟨false,eq⟩
  obtain ⟨i,hi⟩ := diff
  have fire : fires ⟨i,i⟩ x y = true := by
    unfold fires
    simp only
    cases a : x.get i <;> cases b : y.get i <;> simp_all
  exact ⟨⟨i,i⟩, by simp [serve,fire,ordered_both]⟩


/-! Reach is a legality judgment carrying an upper bound on calls. -/
inductive Chain where
  | stop (x : Site)
  | more (x : Site) (s : Bool) (tail : Chain)
  deriving Repr

def Chain.first : Chain → Site
  | .stop a => a
  | .more a _ _ => a

def Chain.place : Chain → Site → Chain
  | .stop _, y => .stop y
  | .more _ s t, y => .more y s t

theorem placed (p : Chain) (y : Site) : (p.place y).first = y := by cases p <;> rfl
theorem same (p : Chain) : p.place p.first = p := by cases p <;> rfl
theorem overwrite (p : Chain) (a b : Site) : (p.place a).place b = p.place b := by
  cases p <;> rfl

inductive Reach : Nat → Chain → Chain → Prop where
  | skip {n p} : Reach n p p
  | act (x : Site) (s : Bool) (p : Chain) (r : Role) :
    Reach 1 (.more x s p)
      (.more (serve s r x p.first).1 s (p.place (serve s r x p.first).2))
  | inside {n p q} (x : Site) (s : Bool) : Reach n p q →
    Reach n (.more x s p) (.more x s q)
  | follow {m n p q w} : Reach m p q → Reach n q w → Reach (m+n) p w

/-- The depth counts edges before the particular even supply. -/
inductive SupplyAt : Nat → Chain → Prop where
  | here {x : Site} {p : Chain} : supplied x p.first → SupplyAt 0 (.more x false p)
  | later {d p} (x : Site) (s : Bool) : SupplyAt d p → SupplyAt (d+1) (.more x s p)

theorem one_edit (x : Site) (p : Chain) (i a : Bool) :
    Reach 1 (.more x false p) (.more (adjust x p.first i a).1 false
      (p.place (adjust x p.first i a).2)) := by
  unfold adjust
  split
  · simp only [same]
    exact .skip
  · exact .act x false p ⟨i,partner x p.first i⟩

theorem edit_supply (x : Site) (p : Chain) (i a : Bool) (h : supplied x p.first) :
    supplied (adjust x p.first i a).1 (p.place (adjust x p.first i a).2).first := by
  rw [placed]
  exact adjust_supply x p.first i a h

theorem local_control (x : Site) (p : Chain) (g : Site) (h : supplied x p.first) :
    ∃ q, Reach 2 (.more x false p) q ∧ q.first = g := by
  have one := one_edit x p true g.a
  have two := one_edit false g.b (x := (adjust x p.first true g.a).1)
    (p := p.place (adjust x p.first true g.a).2)
  refine ⟨_,Reach.follow one two,?_⟩
  rw [Chain.first]
  rw [adjust_head _ _ _ _ (edit_supply x p true g.a h)]
  rw [adjust_head _ _ _ _ h]
  rfl

theorem flip_supply (x : Site) : supplied x x.flip := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> unfold supplied <;> decide

theorem odd_copy (x : Site) (p : Chain) :
    ∃ q, Reach 2 (.more x true p) q ∧ q.first = p.first := by
  by_cases e : x = p.first
  · exact ⟨_,Reach.skip,e⟩
  obtain ⟨r,h⟩ := odd_exchange x p.first e
  refine ⟨_,Reach.follow (.act x true p r) (Reach.skip (n:=1)),?_⟩
  change (serve true r x p.first).1 = p.first
  rw [h]

theorem mobile_control {d : Nat} {p : Chain} (h : SupplyAt d p) (g : Site) :
    ∃ q, Reach (2*d+2) p q ∧ q.first = g := by
  induction h generalizing g with
  | here hs => exact local_control _ _ g hs
  | @later d p x s _ ih =>
    rw [show 2*(d+1)+2=2*d+2+2 by omega]
    cases s
    · obtain ⟨a,h,e⟩ := ih x.flip
      have f : supplied x a.first := by rw [e]; exact flip_supply x
      obtain ⟨q,act,head⟩ := local_control x a g f
      exact ⟨q,.follow (.inside x false h) act,head⟩
    · obtain ⟨a,h,e⟩ := ih g
      obtain ⟨q,act,head⟩ := odd_copy x a
      exact ⟨q,.follow (.inside x true h) act,head.trans e⟩


/-! Track arbitrary carrier identities without allowing them to control a call.
   Label evolution uses exactly the same two transpositions as the bits. -/

universe u
structure Labels (A : Type u) where
  a : A
  b : A

def Labels.get {A : Type u} (v : Labels A) (i : Bool) : A :=
  if i then v.b else v.a

def asLabels {A : Type u} (i : Bool) (a b : A) : Labels A :=
  if i then ⟨b,a⟩ else ⟨a,b⟩

variable {A : Type u}

theorem active_id (i : Bool) (a b : A) : (asLabels i a b).get i = a := by
  cases i <;> rfl

theorem passive_id (i : Bool) (a b : A) : (asLabels i a b).get (!i) = b := by
  cases i <;> rfl

theorem labels_both (i : Bool) (x : Labels A) :
    asLabels i (x.get i) (x.get (!i)) = x := by
  cases i <;> rfl

def motion (s h : Bool) (r : Role) (v : Labels A × Labels A) : Labels A × Labels A :=
  let l := if s then v.2.get r.j else v.1.get r.i
  let p := if h then v.2.get (!r.j) else v.1.get (!r.i)
  let t := if s then v.1.get r.i else v.2.get r.j
  let q := if h then v.1.get (!r.i) else v.2.get (!r.j)
  (asLabels r.i l p, asLabels r.j t q)

theorem motion_twice (s h : Bool) (r : Role) (v : Labels A × Labels A) :
    motion s h r (motion s h r v) = v := by
  cases s <;> cases h <;>
    simp [motion,active_id,passive_id,labels_both]

structure State (A : Type u) where
  sites : Site × Site
  ids : Labels A × Labels A

def turn (s : Bool) (r : Role) (v : State A) : State A :=
  ⟨serve s r v.sites.1 v.sites.2,
   motion s (fires r v.sites.1 v.sites.2) r v.ids⟩

theorem inverse_turn (s : Bool) (r : Role) (v : State A) :
    turn s r (turn s r v) = v := by
  simp [turn,service_involution,firing_fixed,motion_twice]

def run (s : Bool) (v : State A) (w : List Role) : State A :=
  w.foldl (fun t r => turn s r t) v

theorem run_append (s : Bool) (v : State A) (w k : List Role) :
    run s v (w ++ k) = run s (run s v w) k := List.foldl_append

theorem inverse_run (s : Bool) (v : State A) (w : List Role) :
    run s (run s v w) w.reverse = v := by
  induction w generalizing v with
  | nil => rfl
  | cons r w ih =>
    change run s (run s (turn s r v) w) (r :: w).reverse = v
    rw [List.reverse_cons,run_append,ih]
    exact inverse_turn s r v

theorem run_injective (s : Bool) (w : List Role) (v t : State A)
    (h : run s v w = run s t w) : v = t := by
  have hh := congrArg (fun z => run s z w.reverse) h
  exact (inverse_run s v w).symm.trans (hh.trans (inverse_run s t w))

def swapBit (r : Role) (s : Role) : Role := ⟨r.i ^^ s.i, r.j ^^ s.j⟩
def a0 : Role := ⟨false,false⟩
def a1 : Role := ⟨false,true⟩
def a2 : Role := ⟨true,false⟩
def a3 : Role := ⟨true,true⟩
def loopWord (s : Bool) (r : Role) : List Role :=
  (if s then [a0,a1,a2,a3,a1,a2] else [a0,a1,a0,a2,a3,a2]).map (swapBit r)

theorem length_six (s : Bool) (r : Role) : (loopWord s r).length = 6 := by
  cases s <;> rfl

set_option maxHeartbeats 2000000 in
theorem loop_status (s : Bool) (r : Role) (v : State A) :
    (run s v (loopWord s r)).sites = v.sites := by
  rcases v with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,g⟩
  rcases r with ⟨i,j⟩
  cases s <;> cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

set_option maxHeartbeats 2000000 in
theorem loop_transport (s : Bool) (r : Role) (v : State A)
    (hm : v.sites.2.a ≠ v.sites.2.b)
    (he : v.sites.1.get r.i = v.sites.2.get r.j) :
    (run s v (loopWord s r)).ids.2.get r.j = v.ids.1.get r.i := by
  rcases v with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,g⟩
  rcases r with ⟨i,j⟩
  cases s <;> cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact False.elim (hm rfl) | exact False.elim ((show false ≠ true by decide) he) | exact False.elim ((show true ≠ false by decide) he) | rfl


def Holds (v : Labels A) (a : A) : Prop := ∃ i, v.get i = a

theorem matching_role (x : Site) (b : Bool) (h : x.a ≠ x.b) :
    ∃ i, x.get i = b := by
  rcases x with ⟨a,c⟩
  revert h
  cases a <;> cases c <;> cases b <;> decide

theorem carry_one (s : Bool) (v u : State A) (a : A)
    (here : Holds v.ids.1 a) (mixed : v.sites.2.a ≠ v.sites.2.b) :
    ∃ w : List Role, w.length = 6 ∧
      (run s v w).sites = v.sites ∧ (run s u w).sites = u.sites ∧
      Holds (run s v w).ids.2 a := by
  obtain ⟨i,hi⟩ := here
  obtain ⟨j,hj⟩ := matching_role _ (v.sites.1.get i) mixed
  let r : Role := ⟨i,j⟩
  exact ⟨loopWord s r, length_six _ _, loop_status _ _ _, loop_status _ _ _,
    j, (loop_transport s r v mixed hj.symm).trans hi⟩

structure Twin (A : Type u) where
  left : Site
  right : Site
  leftId : Labels A
  rightId : Labels A

def mainState (x y : Twin A) : State A := ⟨(x.left,y.left),(x.leftId,y.leftId)⟩
def otherState (x y : Twin A) : State A := ⟨(x.right,y.right),(x.rightId,y.rightId)⟩
def advance (v u : State A) : Twin A :=
  ⟨v.sites.2,u.sites.2,v.ids.2,u.ids.2⟩

/-- An outward word, one six-call group per edge. Both status words must
    be restored before leaving each edge. Only the front site can participate
    again. The next site along the way has never been used. -/
def Travels (a : A) (x : Twin A) : List (Bool × Twin A) → List (List Role) → Prop
  | [], [] => Holds x.leftId a
  | (s,y)::ys, w::ws =>
    let v := mainState x y
    let u := otherState x y
    w.length = 6 ∧
    (run s v w).sites = v.sites ∧
    (run s u w).sites = u.sites ∧
    Travels a (advance (run s v w) (run s u w)) ys ws
  | _,_ => False

theorem relay (a : A) (x : Twin A) (ys : List (Bool × Twin A))
    (start : Holds x.leftId a)
    (mixed : ∀ p ∈ ys, p.2.left.a ≠ p.2.left.b) :
    ∃ ws, Travels a x ys ws ∧ ws.flatten.length = 6 * ys.length := by
  induction ys generalizing x with
  | nil => exact ⟨[],start,rfl⟩
  | cons t ys ih =>
    rcases t with ⟨s,y⟩
    let v := mainState x y
    let u := otherState x y
    obtain ⟨w,h,e,f,g⟩ := carry_one s v u a start (mixed _ List.mem_cons_self)
    obtain ⟨ws,r,k⟩ := ih (advance (run s v w) (run s u w)) g
      (fun p hp => mixed p (List.mem_cons_of_mem _ hp))
    refine ⟨w :: ws,⟨h,e,f,r⟩,?_⟩
    simp [h,k,Nat.mul_add,Nat.add_comm]

/-- Applying a common inverse preparation cannot identify two destinations. -/
theorem distinct_destinations {P I : Type} (prep undo : P → P)
    (left : ∀ p, prep (undo p) = p)
    (locations : I → P)
    (inj : ∀ i j, locations i = locations j → i = j) (i j : I)
    (e : undo (locations i) = undo (locations j)) : i = j := by
  apply inj
  rw [←left (locations i), e, left]


/-! A sign can be read using three calls of the same two-site link.
The second call reuses exactly one of the first deciding slots. A successful
second call moves the other old deciding slot's status to the slot on the
opposite end, so the final read uses both unselected slots of the first call. -/

def overlap (r : Role) (k : Bool) : Role :=
  if k then ⟨!r.i,r.j⟩ else ⟨r.i,!r.j⟩

def complement (r : Role) : Role := ⟨!r.i,!r.j⟩

theorem overlap_value (s : Bool) (r : Role) (k : Bool) (x y : Site)
    (h : fires (overlap r k) x y = true) :
    fires (complement r)
      (serve s (overlap r k) x y).1 (serve s (overlap r k) x y).2 =
      ((!(fires r x y)) ^^ s) := by
  simp only [complement,serve,h, ite_true]
  cases k
  · change fires ⟨!r.i,!r.j⟩ _ _ = _
    simp only [fires,overlap,Bool.false_eq_true, ite_false,
      ordered_passive, ordered_active,Bool.not_not]
    simp only [fires,overlap,Bool.false_eq_true,ite_false] at h
    cases s <;> cases a : x.get r.i <;> cases b : y.get r.j <;>
      cases c : y.get (!r.j) <;> simp_all
  · simp only [fires,overlap, ite_true, ordered_passive,ordered_active,Bool.not_not]
    simp only [fires,overlap, ite_true] at h
    cases s <;> cases a : x.get r.i <;> cases b : y.get r.j <;>
      cases c : x.get (!r.i) <;> simp_all

def nextFires (t : Bool) (r : Role) (k : Bool) (x y : Site) :=
  fires (overlap r k) (serve t r x y).1 (serve t r x y).2

def finalRead (t s : Bool) (r : Role) (k : Bool) (x y : Site) :=
  let z := serve t r x y
  let q := serve s (overlap r k) z.1 z.2
  fires (complement r) q.1 q.2

theorem same_link (t s : Bool) (r : Role) (k : Bool) (x y : Site)
    (h : fires r x y = true) (g : nextFires t r k x y = true) :
    finalRead t s r k x y = s := by
  unfold finalRead
  dsimp only
  rw [overlap_value _ _ _ _ _ g, firing_fixed, h]
  cases s <;> rfl

theorem missed_first (t s : Bool) (r : Role) (k : Bool) (x y : Site)
    (h : fires r x y = false) (g : nextFires t r k x y = true) :
    finalRead t s r k x y = !s := by
  unfold finalRead
  dsimp only
  rw [overlap_value _ _ _ _ _ g, firing_fixed,h]
  cases s <;> rfl



/-! If the crossings differ but the first copy's two passengers have equal
status, the other copy's choice of passenger permutation still describes
the binary update in both. Thus a discrepancy is transported by the other
copy's actual identity permutation until a trigger. -/

def trigger (r : Role) (x y v w : Site) : Prop :=
  fires r x y ≠ fires r v w ∧ x.get (!r.i) ≠ y.get (!r.j)

def shade (x : Site) : Labels Bool := ⟨x.a,x.b⟩
def shades (z : Site × Site) := (shade z.1, shade z.2)
def xorLabels (x y : Labels Bool) : Labels Bool := ⟨x.a ^^ y.a,x.b ^^ y.b⟩
def mismatch (x y : Site × Site) :=
  (xorLabels (shade x.1) (shade y.1),xorLabels (shade x.2) (shade y.2))

theorem shade_get (x : Site) (i : Bool) : (shade x).get i = x.get i := by
  cases i <;> rfl

theorem shade_ordered (i a b : Bool) :
    shade (ordered i a b) = asLabels i a b := by
  cases i <;> rfl

theorem motion_status (s : Bool) (r : Role) (x y : Site) :
    shades (serve s r x y) = motion s (fires r x y) r (shades (x,y)) := by
  simp only [serve,shades,shade_ordered,motion,shade_get]

theorem no_trigger (s : Bool) (r : Role) (x y v w : Site)
    (h : ¬trigger r x y v w) :
    shades (serve s r x y) = motion s (fires r v w) r (shades (x,y)) := by
  rw [motion_status]
  by_cases e : fires r x y = fires r v w
  · rw [e]
  have p : x.get (!r.i) = y.get (!r.j) :=
    Decidable.byContradiction (fun k => h ⟨e,k⟩)
  simp [motion, shades, shade_get,p]

theorem xor_order (i x y a b : Bool) :
    xorLabels (asLabels i x y) (asLabels i a b) =
    asLabels i (x ^^ a) (y ^^ b) := by
  cases i <;> rfl

theorem xor_choice (j x y a b : Bool) :
    ((if j then x else y) ^^ (if j then a else b)) =
    if j then x ^^ a else y ^^ b := by cases j <;> rfl

theorem xor_get (x y : Labels Bool) (i : Bool) :
    (xorLabels x y).get i = (x.get i ^^ y.get i) := by
  cases i <;> rfl

theorem motion_xor (s h : Bool) (r : Role) (u v : Labels Bool × Labels Bool) :
    let a := motion s h r u
    let b := motion s h r v
    (xorLabels a.1 b.1,xorLabels a.2 b.2) =
      motion s h r (xorLabels u.1 v.1,xorLabels u.2 v.2) := by
  simp only [motion,xor_order,xor_get,xor_choice]

theorem carried_difference (s : Bool) (r : Role) (x y v w : Site)
    (h : ¬trigger r x y v w) :
    mismatch (serve s r x y) (serve s r v w) =
      motion s (fires r v w) r (mismatch (x,y) (v,w)) := by
  have k := motion_xor s (fires r v w) r (shades (x,y)) (shades (v,w))
  dsimp only at k
  rw [←no_trigger s r x y v w h,←motion_status s r v w] at k
  exact k


end Relay

