module

public import Std

@[expose] public section

namespace Distinctions.Observer.RallyTransfer

abbrev Key := Fin 8
abbrev Particle := Key × Bool

private theorem xor_bound : ∀ x y : Key, x.val ^^^ y.val < 8 := by decide

/-- The full three-bit XOR. No modular truncation is needed. -/
def xor (x y : Key) : Key := ⟨x.val ^^^ y.val, xor_bound x y⟩

/-- The two high bits have opposite values. -/
def tau (k : Key) : Bool := (k.val.testBit 1) ^^ (k.val.testBit 2)

def p (k : Key) : Key :=
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 3
  | _ => 7

theorem tau_table : ∀ k : Key, tau k = true ↔ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide

def keys (k l : Key) : Key × Key :=
  let t := p (xor k l)
  (xor l t, xor k t)

inductive Op where
  | idle | swap | left | right
  deriving DecidableEq

def op (k l : Key) : Op :=
  match (xor k l).val with
  | 0 | 5 => .swap
  | 3 | 4 => if tau k then .right else .left
  | 2 => if tau k then .left else .right
  | _ => .idle

def Op.act (s : Op) (w : Bool × Bool) : Bool × Bool :=
  match s with
  | .idle => w
  | .swap => w.swap
  | .left => (w.1 ^^ w.2, w.2)
  | .right => (w.1, w.1 ^^ w.2)

def Op.mirror : Op → Op
  | .left => .right
  | .right => .left
  | t => t

theorem keys_involutive : ∀ k l : Key,
    keys (keys k l).1 (keys k l).2 = (k,l) := by decide

theorem keys_symm : ∀ k l : Key,
    keys l k = (keys k l).swap := by decide

theorem op_preserved : ∀ k l : Key,
    op (keys k l).1 (keys k l).2 = op k l := by decide

theorem op_mirror : ∀ k l : Key,
    op l k = (op k l).mirror := by decide

theorem Op.act_twice (s : Op) (w : Bool × Bool) : s.act (s.act w) = w := by
  rcases w with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> rfl

theorem Op.exchange (s : Op) (w : Bool × Bool) :
    s.mirror.act w.swap = (s.act w).swap := by
  rcases w with ⟨a,b⟩
  cases s <;> cases a <;> cases b <;> rfl

def combine (u : Key × Key) (w : Bool × Bool) : Particle × Particle :=
  ((u.1,w.1),(u.2,w.2))

def gate (x y : Particle) : Particle × Particle :=
  combine (keys x.1 y.1) ((op x.1 y.1).act (x.2,y.2))

/-- The same gate undoes itself on the whole two-particle state space. -/
theorem self_inverse (x y : Particle) :
    gate (gate x y).1 (gate x y).2 = (x,y) := by
  change combine (keys (keys x.1 y.1).1 (keys x.1 y.1).2)
    ((op (keys x.1 y.1).1 (keys x.1 y.1).2).act
      ((op x.1 y.1).act (x.2,y.2))) = _
  rw [keys_involutive, op_preserved, Op.act_twice]
  rfl

/-- Exchanging both input labels exchanges both output labels. -/
theorem exchange (x y : Particle) : gate y x = (gate x y).swap := by
  change combine (keys y.1 x.1) ((op y.1 x.1).act (x.2,y.2).swap) = _
  rw [keys_symm, op_mirror, Op.exchange]
  rfl

/-- One visitor crosses A and then B. Slots are indexed by particles. -/
def visit (a b x : Particle) : Particle × Particle × Particle :=
  let (a',x') := gate a x
  let (b',x'') := gate b x'
  (a',b',x'')

/-- Interact with X, then Y, then Z, keeping the two outgoing
residents as the next pair of incoming residents after each visit. -/
def run (a b x y z : Particle) :
    Particle × Particle × Particle × Particle × Particle :=
  let (a1,b1,x1) := visit a b x
  let (a2,b2,y1) := visit a1 b1 y
  let (a3,b3,z1) := visit a2 b2 z
  (a3,b3,x1,y1,z1)

private theorem contact (k l r s : Key) (t : Op) (a b : Bool)
    (h : keys k l = (r,s) ∧ op k l = t) :
    gate (k,a) (l,b) = combine (r,s) (t.act (a,b)) := by
  change combine (keys k l) ((op k l).act (a,b)) = _
  rw [h.1, h.2]

/-- Three-bit identities for the possible ordered contacts.
Only keys are enumerated. The sign equations below use the shared gate. -/
private theorem itinerary : ∀ k : Key, tau k = false →
    (keys k (xor k 2) = (k,xor k 2) ∧ op k (xor k 2) = .right) ∧
    (keys k (xor k 3) = (xor k 7,xor k 4) ∧ op k (xor k 3) = .left) ∧
    (keys k (xor k 4) = (xor k 1,xor k 5) ∧ op k (xor k 4) = .left) ∧
    (keys (xor k 7) (xor k 2) = (xor k 4,xor k 1) ∧
      op (xor k 7) (xor k 2) = .swap) ∧
    (keys (xor k 1) (xor k 1) = (xor k 1,xor k 1) ∧
      op (xor k 1) (xor k 1) = .swap) ∧
    (keys (xor k 4) k = (xor k 5,xor k 1) ∧ op (xor k 4) k = .right) := by
  decide

theorem service (k : Key) (h : tau k = false) (a b u : Bool) :
    visit (k,a) (k,b) (xor k 2,u) =
      ((k,a),(k,b),(xor k 2,u ^^ (a ^^ b))) := by
  obtain ⟨key,_⟩ := itinerary k h
  unfold visit
  rw [contact _ _ _ _ _ _ _ key]
  dsimp only [combine, Op.act]
  rw [contact _ _ _ _ _ _ _ key]
  cases a <;> cases b <;> cases u <;> rfl

theorem afterX (k : Key) (h : tau k = false) (a b c : Bool) :
    visit (k,a) (k,b) (xor k 3,c) =
      ((xor k 7,a ^^ c),(xor k 1,b ^^ c),(xor k 5,c)) := by
  obtain ⟨_,x1,x2,_⟩ := itinerary k h
  unfold visit
  rw [contact _ _ _ _ _ _ _ x1]
  dsimp only [combine, Op.act]
  rw [contact _ _ _ _ _ _ _ x2]
  rfl

theorem afterY (k : Key) (h : tau k = false) (u v d : Bool) :
    visit (xor k 7,u) (xor k 1,v) (xor k 2,d) =
      ((xor k 4,d),(xor k 1,u),(xor k 1,v)) := by
  obtain ⟨_,_,_,y1,y2,_⟩ := itinerary k h
  unfold visit
  rw [contact _ _ _ _ _ _ _ y1]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ y2]
  rfl

theorem afterZ (k : Key) (h : tau k = false) (d u e : Bool) :
    visit (xor k 4,d) (xor k 1,u) (k,e) =
      ((xor k 5,d),(xor k 1,d ^^ e),(xor k 1,u)) := by
  obtain ⟨_,_,_,_,z2,z1⟩ := itinerary k h
  unfold visit
  rw [contact _ _ _ _ _ _ _ z1]
  dsimp only [combine, Op.act]
  rw [contact _ _ _ _ _ _ _ z2]
  rfl

/-- Three visitors transfer the two original signs in recoverable
form to the final two visitors. Every incoming sign is arbitrary. -/
theorem transfer (k : Key) (h : tau k = false) (a b c d e : Bool) :
    run (k,a) (k,b) (xor k 3,c) (xor k 2,d) (k,e) =
      ((xor k 5,d), (xor k 1,d ^^ e), (xor k 5,c),
       (xor k 1,b ^^ c), (xor k 1,a ^^ c)) := by
  unfold run
  rw [afterX k h]
  dsimp only
  rw [afterY k h]
  dsimp only
  rw [afterZ k h]

/-! ### Three right movers and five left movers
All keys are given relative to a base k satisfying tau k = false.
Every gate's left argument is the right mover, with unchanged particle
identity. No output sign, including the auxiliary signs, is suppressed. -/

abbrev Five := Particle × Particle × Particle × Particle × Particle

def row (r : Particle) (w : Five) : Particle × Five :=
  let (u,v,c,d,e) := w
  let (r1,u1) := gate r u
  let (r2,v1) := gate r1 v
  let (r3,c1) := gate r2 c
  let (r4,d1) := gate r3 d
  let (r5,e1) := gate r4 e
  (r5,u1,v1,c1,d1,e1)

def block (r s t : Particle) (w : Five) :
    Particle × Particle × Particle × Five :=
  let (r',w1) := row r w
  let (s',w2) := row s w1
  let (t',w3) := row t w2
  (r',s',t',w3)

private theorem more_contacts : ∀ k : Key, tau k = false →
    (keys (xor k 3) (xor k 6) = (k,xor k 5) ∧
      op (xor k 3) (xor k 6) = .swap) ∧
    (keys (xor k 1) (xor k 5) = (k,xor k 4) ∧
      op (xor k 1) (xor k 5) = .left) ∧
    (keys (xor k 7) (xor k 4) = (k,xor k 3) ∧
      op (xor k 7) (xor k 4) = .left) ∧
    (keys k (xor k 5) = (xor k 3,xor k 6) ∧
      op k (xor k 5) = .swap) ∧
    (keys (xor k 3) (xor k 1) = (xor k 3,xor k 1) ∧
      op (xor k 3) (xor k 1) = .left) := by
  decide

theorem row1 (k : Key) (h : tau k = false) (a u v c d e : Bool) :
    row (xor k 3,a)
        ((xor k 6,u), (xor k 2,v), (xor k 3,c), (xor k 2,d), (k,e)) =
    ((xor k 5,d),
     (xor k 5,a),(xor k 2,u ^^ v),(xor k 4,c),(xor k 1,u ^^ c),
     (xor k 1,d ^^ e)) := by
  obtain ⟨g2,g3,_,g4,_,g5⟩ := itinerary k h
  obtain ⟨g1,_⟩ := more_contacts k h
  unfold row
  dsimp only
  rw [contact _ _ _ _ _ _ _ g1]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g2]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g3]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g4]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g5]
  rfl

theorem row2 (k : Key) (h : tau k = false) (b a v c d e : Bool) :
    row (xor k 1,b)
        ((xor k 5,a),(xor k 2,v),(xor k 4,c),(xor k 1,d),(xor k 1,e)) =
    ((xor k 1,e),
     (xor k 4,a),(xor k 2,(b ^^ a) ^^ v),(xor k 5,c),
     (xor k 1,b ^^ a ^^ c),(xor k 1,d)) := by
  obtain ⟨g2,_,g3,_,g4,_⟩ := itinerary k h
  obtain ⟨_,g1,_⟩ := more_contacts k h
  unfold row
  dsimp only
  rw [contact _ _ _ _ _ _ _ g1]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g2]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g3]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g4]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g4]
  rfl

theorem row3 (k : Key) (h : tau k = false) (t a v c d e : Bool) :
    row (xor k 7,t)
        ((xor k 4,a),(xor k 2,v),(xor k 5,c),(xor k 1,d),(xor k 1,e)) =
    ((xor k 3,c ^^ d ^^ e),
     (xor k 3,a),(xor k 2,(t ^^ a) ^^ v),(xor k 6,t ^^ a),
     (xor k 1,d),(xor k 1,e)) := by
  obtain ⟨g2,_⟩ := itinerary k h
  obtain ⟨_,_,g1,g3,g4⟩ := more_contacts k h
  unfold row
  dsimp only
  rw [contact _ _ _ _ _ _ _ g1]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g2]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g3]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g4]
  dsimp only [combine, Op.act, Prod.swap]
  rw [contact _ _ _ _ _ _ _ g4]
  rfl

/-- Two crossed rows, at the intermediate service cut. -/
def twoRows (r s : Particle) (w : Five) : Particle × Particle × Five :=
  let (r',w1) := row r w
  let (s',w2) := row s w1
  (r',s',w2)

/-- Relation transferred from the original three inputs. -/
def rel (a b u : Bool) := a ^^ b ^^ u

private theorem intermediateEq :
    ∀ a b u v : Bool, ((b ^^ a) ^^ (u ^^ v)) = (v ^^ rel a b u) := by decide

private theorem inheritedEq :
    ∀ a b u c : Bool, ((b ^^ a ^^ c) ^^ (u ^^ c)) = (rel a b u) := by decide

private theorem rightEq :
    ∀ a b u c : Bool,
    ((c ^^ (b ^^ a ^^ c)) ^^ (u ^^ c)) = (c ^^ rel a b u) := by decide

private theorem lateEq :
    ∀ a t r v : Bool,
    ((t ^^ a) ^^ (v ^^ r)) = ((v ^^ r) ^^ (t ^^ a)) := by decide

/-- The second left mover already carries its input toggled by the
relation at the end of the second row. The third row can change it. -/
theorem first_service (k : Key) (h : tau k = false) (a b u v c d e : Bool) :
    twoRows (xor k 3,a) (xor k 1,b)
        ((xor k 6,u), (xor k 2,v), (xor k 3,c), (xor k 2,d), (k,e)) =
    ((xor k 5,d),(xor k 1,d ^^ e),
     (xor k 4,a),(xor k 2,v ^^ rel a b u),(xor k 5,c),
     (xor k 1,b ^^ a ^^ c),(xor k 1,u ^^ c)) := by
  unfold twoRows
  rw [row1 k h]
  dsimp only
  rw [row2 k h]
  dsimp only
  rw [intermediateEq]

private theorem addRow (r s t : Particle) (w : Five) :
    block r s t w =
      ((twoRows r s w).1,(twoRows r s w).2.1,row t (twoRows r s w).2.2) := by
  rfl

/-- All 15 encounters, including the later change to the second left mover. -/
theorem complete_block (k : Key) (h : tau k = false)
    (a b t u v c d e : Bool) :
    block (xor k 3,a) (xor k 1,b) (xor k 7,t)
        ((xor k 6,u), (xor k 2,v), (xor k 3,c), (xor k 2,d), (k,e)) =
    ((xor k 5,d),(xor k 1,d ^^ e),(xor k 3,c ^^ rel a b u),
     (xor k 3,a),(xor k 2,v ^^ rel a b u ^^ (t ^^ a)),(xor k 6,t ^^ a),
     (xor k 1,b ^^ a ^^ c),(xor k 1,u ^^ c)) := by
  rw [addRow, first_service k h]
  dsimp only
  rw [row3 k h, rightEq, lateEq]

/-- Project the last two left movers and cross them with the next visitor. -/
def nextVisit (z : Particle × Particle × Particle × Five) (x : Particle) :=
  let (p,q) := z.2.2.2.2.2.2
  visit p q x

theorem inherit_service (k : Key) (h : tau k = false)
    (a b t u v c d e w : Bool) :
    nextVisit (block (xor k 3,a) (xor k 1,b) (xor k 7,t)
        ((xor k 6,u), (xor k 2,v), (xor k 3,c), (xor k 2,d), (k,e)))
        (xor k 3,w) =
    ((xor k 1,b ^^ a ^^ c),(xor k 1,u ^^ c),(xor k 3,w ^^ rel a b u)) := by
  have live : ∀ j : Key, tau j = false →
      tau (xor j 1) = false ∧ xor (xor j 1) 2 = xor j 3 := by decide
  obtain ⟨ht,hx⟩ := live k h
  rw [complete_block k h]
  dsimp only [nextVisit]
  have hs := service (xor k 1) ht (b ^^ a ^^ c) (u ^^ c) w
  rw [hx, inheritedEq] at hs
  exact hs

/-! ### Any finite succession

The visitor keys are specified relative to the current pair. This is an
input condition on the sequence of contacts. The theorem does not generate
the schedule. We retain every departing particle. The list is a mathematical
grouping of those outputs, not an extra physical clock. -/

abbrev Pair := Particle × Particle
abbrev Visitors := Bool × Bool × Bool
abbrev Departures := Particle × Particle × Particle

def carries (w : Pair) (r : Bool) : Prop :=
  ∃ (k : Key) (a b : Bool), tau k = false ∧ w = ((k,a),(k,b)) ∧ (a ^^ b) = r

def handover (w : Pair) (v : Visitors) : Pair × Departures :=
  let k := w.1.1
  let (c,d,e) := v
  let (a',b',x',y',z') :=
    run w.1 w.2 (xor k 3,c) (xor k 2,d) (k,e)
  ((y',z'),(a',b',x'))

theorem handover_formula (k : Key) (h : tau k = false) (a b c d e : Bool) :
    handover ((k,a),(k,b)) (c,d,e) =
    (((xor k 1,b ^^ c),(xor k 1,a ^^ c)),
     (xor k 5,d),(xor k 1,d ^^ e),(xor k 5,c)) := by
  unfold handover
  dsimp only
  rw [transfer k h]

theorem handover_preserves {w : Pair} {r : Bool} (hw : carries w r) (v : Visitors) :
    carries (handover w v).1 r := by
  obtain ⟨k,a,b,h,rfl,rfl⟩ := hw
  obtain ⟨c,d,e⟩ := v
  rw [handover_formula k h]
  have next : ∀ j : Key, tau j = false → tau (xor j 1) = false := by decide
  refine ⟨xor k 1, b ^^ c, a ^^ c, next k h, rfl, ?_⟩
  cases a <;> cases b <;> cases c <;> rfl

def generations (w : Pair) : List Visitors → Pair × List Departures
  | [] => (w,[])
  | v :: vs =>
    let q := handover w v
    let t := generations q.1 vs
    (t.1,q.2 :: t.2)

theorem generations_preserve {w : Pair} {r : Bool} (hw : carries w r)
    (vs : List Visitors) : carries (generations w vs).1 r := by
  induction vs generalizing w with
  | nil => exact hw
  | cons v vs ih => exact ih (handover_preserves hw v)

/-- A visitor of the service type reads exactly the original relation
after every number of successions. The pair itself is unchanged. -/
theorem generations_service {w : Pair} {r : Bool} (hw : carries w r)
    (vs : List Visitors) (u : Bool) :
    let t := (generations w vs).1
    visit t.1 t.2 (xor t.1.1 2,u) =
       (t.1,t.2,(xor t.1.1 2,u ^^ r)) := by
  obtain ⟨k,a,b,h,ht,rfl⟩ := generations_preserve hw vs
  rw [ht]
  exact service k h a b u

def recoverOne (w : Pair) (d : Departures) : Pair × Visitors :=
  let k := xor w.1.1 1
  let c := d.2.2.2
  (((k,w.2.2 ^^ c),(k,w.1.2 ^^ c)),c,d.1.2,d.1.2 ^^ d.2.1.2)

theorem recoverOne_handover {w : Pair} {r : Bool} (hw : carries w r) (v : Visitors) :
    recoverOne (handover w v).1 (handover w v).2 = (w,v) := by
  obtain ⟨k,a,b,h,rfl,rfl⟩ := hw
  obtain ⟨c,d,e⟩ := v
  rw [handover_formula k h]
  dsimp only [recoverOne]
  have sameKey : ∀ j : Key, xor (xor j 1) 1 = j := by decide
  have cancel : ∀ i j : Bool, ((i ^^ j) ^^ j) = i := by decide
  have cancel' : ∀ i j : Bool, (i ^^ (i ^^ j)) = j := by decide
  rw [sameKey, cancel, cancel, cancel']

def recoverAll (w : Pair) : List Departures → Pair × List Visitors
  | [] => (w,[])
  | x :: xs =>
    let t := recoverAll w xs
    let prev := recoverOne t.1 x
    (prev.1,prev.2 :: t.2)

/-- No input sign is lost to the succession. The last pair and the actual
departures suffice to recover the launch pair and every visitor's signs. -/
theorem recover_generations {w : Pair} {r : Bool} (hw : carries w r)
    (vs : List Visitors) :
    recoverAll (generations w vs).1 (generations w vs).2 = (w,vs) := by
  induction vs generalizing w with
  | nil => rfl
  | cons v vs ih =>
    simp only [generations, recoverAll, ih (handover_preserves hw v), recoverOne_handover hw v]

/-- The pair serving as the first parents consists of the last two
left-moving particles of the raw 3 by 5 encounter. -/
def founders (k : Key) (a b t u v c d e : Bool) : Pair :=
  (block (xor k 3,a) (xor k 1,b) (xor k 7,t)
    ((xor k 6,u), (xor k 2,v), (xor k 3,c), (xor k 2,d), (k,e))).2.2.2.2.2.2

theorem founders_carry (k : Key) (h : tau k = false) (a b t u v c d e : Bool) :
    carries (founders k a b t u v c d e) (rel a b u) := by
  unfold founders
  rw [complete_block k h]
  have next : ∀ j : Key, tau j = false → tau (xor j 1) = false := by decide
  exact ⟨xor k 1, b ^^ a ^^ c, u ^^ c, next k h, rfl, inheritedEq a b u c⟩

/-- From the three initial contributions to the final visitor, including
any finite sequence of intervening handovers with arbitrary signs. -/
theorem founders_to_service (k : Key) (h : tau k = false) (a b t u v c d e : Bool)
    (vs : List Visitors) (probe : Bool) :
    let pair := (generations (founders k a b t u v c d e) vs).1
    visit pair.1 pair.2 (xor pair.1.1 2,probe) =
      (pair.1,pair.2,(xor pair.1.1 2,probe ^^ rel a b u)) :=
  generations_service (founders_carry k h a b t u v c d e) vs probe

end Distinctions.Observer.RallyTransfer
