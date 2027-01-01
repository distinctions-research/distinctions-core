module

public import Std

@[expose] public section

/- Exact finite two-bit contact on the quadrant, as in packet.py. Ready tiles
   are represented by their two labels. Incident packets include all six bits.
   Claims about inputs apply to packets produced by emitStrong. -/
namespace Cursorless

abbrev Pair := Bool × Bool
abbrev Tri := Bool × Bool × Bool
abbrev Tile := Bool × Bool × Bool × Bool
abbrev Packet := Tile × Pair

def ready (a : Pair) : Tile := (a.1,a.1,a.2,a.2)
def labels (t : Tile) : Pair := (t.1,t.2.2.2)
def par (t : Tile) : Pair := (t.1 ^^ t.2.1, t.2.2.1 ^^ t.2.2.2)
def write (a : Pair) (x y : Bool) : Tile := (a.1,a.1 ^^ x,a.2 ^^ y,a.2)

theorem par_write (a : Pair) (x y : Bool) : par (write a x y) = (x,y) := by
  obtain ⟨p,q⟩ := a
  cases p <;> cases q <;> cases x <;> cases y <;> rfl

theorem par_ready (a : Pair) : par (ready a) = (false,false) := by
  obtain ⟨p,q⟩ := a
  cases p <;> cases q <;> rfl

theorem keep_labels (a : Pair) (x y : Bool) : labels (write a x y) = a := rfl
theorem ready_labels (a : Pair) : labels (ready a) = a := rfl
theorem clean (a : Pair) : write a false false = ready a := by
  obtain ⟨p,q⟩ := a
  cases p <;> cases q <;> rfl

/- Two-bit payload variant. The incident syndrome already distinguishes
   occupied packets from ready material. No occupancy bit is used. -/
def emitStrong (a f : Pair) (e : Bool) : Tile × Pair :=
  ((a.1 ^^ e,a.1,a.2,a.2 ^^ (!e)),(f.1 ^^ a.1,f.2 ^^ a.2))

def repairStrong (s : Tile × Pair) : Pair × Pair × Bool :=
  let t := s.1
  ((t.2.1,t.2.2.1),(s.2.1 ^^ t.2.1,s.2.2 ^^ t.2.2.1),t.1 ^^ t.2.1)

theorem repair_strong (a f : Pair) (e : Bool) :
    repairStrong (emitStrong a f e) = (a,f,e) := by
  obtain ⟨p,q⟩ := a
  obtain ⟨u,v⟩ := f
  cases p <;> cases q <;> cases u <;> cases v <;> cases e <;> rfl

theorem incident_strong (a f : Pair) (e : Bool) :
    par (emitStrong a f e).1 = (e,!e) := by
  obtain ⟨p,q⟩ := a
  cases p <;> cases q <;> cases e <;> rfl

theorem disjoint_strong (a f b : Pair) (e : Bool) :
    (emitStrong a f e).1 ≠ ready b := by
  intro h
  have bad := congrArg par h
  rw [incident_strong,par_ready] at bad
  cases e <;> contradiction

-- Every incident packet carrying the allowed syndrome is in the tested domain.
theorem all_incidents (s : Packet) (h : (par s.1).1 ≠ (par s.1).2) :
    let r := repairStrong s
    emitStrong r.1 r.2.1 r.2.2 = s := by
  obtain ⟨⟨x,a,b,y⟩,u,v⟩ := s
  cases x <;> cases a <;> cases b <;> cases y <;>
    first | exact False.elim (h rfl) | cases u <;> cases v <;> rfl

def maj (z : Tri) : Bool :=
  let (a,b,c) := z
  (a && b) || (b && c) || (c && a)
def chart (z : Tri) : Tri := (maj z,z.1 ^^ z.2.1,z.2.1 ^^ z.2.2)
def undo (z : Tri) : Tri :=
  let (h,u,v) := z
  let b := h ^^ (u && v)
  (u ^^ b,b,v ^^ b)
def basis (z : Tri) : Tri := (z.2.1,z.2.1 ^^ z.1 ^^ true,z.2.2)
def unbasis (z : Tri) : Tri := (z.1 ^^ z.2.1 ^^ true,z.1,z.2.2)
def exchange (x y : Tri) : Tri × Tri :=
  let (h,u,v) := chart x
  let (g,a,b) := chart y
  if h && g then (basis (h,u,v ^^ b),basis (g,b,a ^^ u))
  else (basis (h,u,v),basis (g,a,b))
def recover (x y : Tri) : Tri × Tri :=
  let (h,u,v) := unbasis x
  let (g,a,b) := unbasis y
  if h && g then (undo (h,u,v ^^ a),undo (g,b ^^ u,a))
  else (undo (h,u,v),undo (g,a,b))

theorem full_exchange (x y : Tri) :
    recover (exchange x y).1 (exchange x y).2 = (x,y) := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

def mask (z : Tri) : Tri := (z.1 || z.2.1,z.2.1 || z.2.2,z.2.2 || z.1)
def side (z : Tri) : Tri :=
  if z.1 == z.2.1 then (true,true,true) else mask (undo (unbasis z))
def selectHit (d : Bool) (Y : Tri) : Tri := if d then Y else (false,false,false)

theorem either_side (z : Tri) :
    let w := exchange z z
    side w.1 = mask z ∧ side w.2 = mask z ∧
    (w.1.1 == w.1.2.1) = maj z ∧ (w.2.1 == w.2.2.1) = maj z ∧
    (maj z = true → w.1.2.2 = false ∧ w.2.2.2 = false) := by
  obtain ⟨a,b,c⟩ := z
  cases a <;> cases b <;> cases c <;> decide

structure Stock where
  C : Pair
  P : Pair
  Q : Pair
  Y : Tri
  p : Bool
  q : Bool

structure Post where
  east : Packet
  north : Packet
  a : Tile
  b : Tile
  stay : Tile
  left : Pair
  right : Pair
  waitY : Option Tri

def outgoing (s : Stock) (z : Tri) : Tile × Tile :=
  let w := exchange z z
  let c := write s.C w.1.2.2 w.2.2.2
  if maj z then (c,ready s.P) else (ready s.P,c)

theorem ready_out (s : Stock) (z : Tri) :
    (outgoing s z).1 = ready (if maj z then s.C else s.P) := by
  obtain ⟨a,b,c⟩ := z
  cases a <;> cases b <;> cases c <;> first | rfl | exact clean s.C

def forward (w v : Packet) (s : Stock) : Post :=
  let A := repairStrong w
  let B := repairStrong v
  let d := A.2.2 ^^ B.2.2
  let z := selectHit d s.Y
  let lr := exchange z z
  let ab := (A.2.2,B.2.2)
  ⟨emitStrong (labels (outgoing s z).1) (if d then B.2.1 else A.2.1) s.p,
    emitStrong s.Q (if d then A.2.1 else B.2.1) s.q,
    write A.1 lr.1.1 lr.2.1,write B.1 lr.1.2.1 lr.2.2.1,
    (outgoing s z).2,ab,ab,if d then none else some s.Y⟩

def read (m : Post) (j : Bool) : Pair × Tri :=
  let bit := fun p : Pair => if j then p.2 else p.1
  (if j then m.right else m.left,side (bit (par m.a),bit (par m.b),bit (par m.stay)))

def reverse (m : Post) : Packet × Packet × Stock :=
  let E := repairStrong m.east
  let Q := repairStrong m.north
  let d := m.left.1 ^^ m.left.2
  let hi := (par m.a).1 == (par m.b).1
  let c := if hi then ready E.1 else m.stay
  let P := if hi then labels m.stay else E.1
  let Y := recover ((par m.a).1,(par m.b).1,(par c).1)
                   ((par m.a).2,(par m.b).2,(par c).2)
  (emitStrong (labels m.a) (if d then Q.2.1 else E.2.1) m.left.1,
   emitStrong (labels m.b) (if d then E.2.1 else Q.2.1) m.left.2,
   ⟨labels c,P,Q.1,if d then Y.1 else m.waitY.getD (false,false,false),E.2.2,Q.2.2⟩)

theorem routed (A B : Pair) (f k : Pair) (x y : Bool) (s : Stock) :
    let m := forward (emitStrong A f x) (emitStrong B k y) s
    let d := x ^^ y
    repairStrong m.east = (if maj (selectHit d s.Y) then s.C else s.P,if d then k else f,s.p) ∧
    repairStrong m.north = (s.Q,if d then f else k,s.q) := by
  simp only [forward, repair_strong, ready_out, ready_labels, and_self]


set_option maxHeartbeats 1200000

theorem independent_reads (A B : Pair) (f k : Pair) (x y : Bool) (s : Stock) :
    let m := forward (emitStrong A f x) (emitStrong B k y) s
    let receipt := ((x,y),mask (selectHit (x ^^ y) s.Y))
    read m false = receipt ∧ read m true = receipt := by
  simp only [read,forward,repair_strong,outgoing,par_write]
  generalize selectHit (x ^^ y) s.Y = z
  obtain ⟨a,b,c⟩ := z
  cases a <;> cases b <;> cases c <;> simp [maj, exchange, chart, basis, par_write, par_ready] <;> decide

theorem exact_reversal (A B : Pair) (f k : Pair) (x y : Bool) (s : Stock) :
    reverse (forward (emitStrong A f x) (emitStrong B k y) s) =
    (emitStrong A f x,emitStrong B k y,s) := by
  simp only [reverse,forward,repair_strong,ready_out,ready_labels,par_write,keep_labels]
  generalize (x ^^ y) = d
  obtain ⟨C,P,Q,⟨a,b,c⟩,p,q⟩ := s
  cases d
  · simp [outgoing, selectHit, par_write, keep_labels, ready_labels, maj, chart, exchange, basis]
  · cases a <;> cases b <;> cases c <;>
      simp [outgoing, selectHit, par_write, keep_labels, ready_labels, par_ready, maj, chart, exchange, basis, recover, undo, unbasis]


theorem accepted_reversal (w v : Packet) (s : Stock)
    (hw : (par w.1).1 ≠ (par w.1).2) (hv : (par v.1).1 ≠ (par v.1).2) :
    reverse (forward w v s) = (w,v,s) := by
  rw [← all_incidents w hw, ← all_incidents v hv]
  exact exact_reversal _ _ _ _ _ _ _

/- The formal read expression mentions the last lane. In a high branch the
   result is unchanged for every replacement, even without the original lane. -/
theorem no_third_access (a t u : Bool) : side (a,a,t) = side (a,a,u) := by
  cases a <;> rfl

def source (k : Nat) : Tri :=
  selectHit (k.testBit 3) (k.testBit 2,k.testBit 1,k.testBit 0)
def tally (pred : Tri → Bool → Bool) : Nat :=
  ((List.range 32).filter fun n => pred (source n) (n.testBit 4)).length

theorem fair_counts :
    tally (fun z _ => maj z) = 8 ∧
    tally (fun z _ => maj z && z.2.2) = 6 ∧
    tally (fun z p => maj z && z.2.2 && p) = 3 := by decide

/- General reflection identity. Counts use the four equally weighted symbols
   -1, stay A, stay B, +1. free n k is the unrestricted count ending at +k.
   Reflection symmetry gives the same count at -k. alive n d counts words
   starting at distance d whose first n steps avoid zero, including time zero.
   Divide either count by 4^n for the associated probability. -/
namespace LazyWalk

def free : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => 2 * free n 0 + 2 * free n 1
  | n+1, k+1 => free n k + 2 * free n (k+1) + free n (k+2)

def alive : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 1
  | n+1, d+1 => alive n d + 2 * alive n (d+1) + alive n (d+2)

-- Sum of free counts over integer positions 1-d through d.
def image (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => image n d + free n d + free n (d+1)

theorem image_zero (d : Nat) : image 0 (d+1) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [image, ih, free, free]

theorem image_step (n d : Nat) :
    image (n+1) (d+1) = image n d + 2 * image n (d+1) + image n (d+2) := by
  induction d with
  | zero =>
    simp only [image,free,Nat.reduceAdd,Nat.zero_add]
    omega
  | succ d ih =>
    rw [image, ih, free, free]
    have p := show image n (d+1) = image n d + free n d + free n (d+1) by rw [image]
    have q := show image n (d+2) = image n (d+1) + free n (d+1) + free n (d+2) by rw [image]
    have r := show image n (d+3) = image n (d+2) + free n (d+2) + free n (d+3) by rw [image]
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega

theorem reflection (n d : Nat) : alive n d = image n d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => rfl
    | succ d => rw [alive,image_zero]
  | succ n ih =>
    cases d with
    | zero => rfl
    | succ d => rw [alive,ih,ih,ih,image_step]

-- Binomial coefficients from Pascal's rule. No mathlib dependency.
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem beyond (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]

theorem edge (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose,ih,beyond n (n+1) (by omega)]

theorem symmetry (a b : Nat) : choose (a+b) a = choose (a+b) b := by
  induction a generalizing b with
  | zero => rw [Nat.zero_add, edge, choose]
  | succ a ih =>
    induction b with
    | zero => rw [Nat.add_zero, edge, choose]
    | succ b jh =>
      rw [Nat.add_succ,choose,choose]
      have h := ih (b+1)
      rw [show a+(b+1) = a+1+b by omega] at h
      omega

theorem central_step (n : Nat) :
    choose (2*n+2) (n+1) = 2 * choose (2*n) n + 2 * choose (2*n) (n+1) := by
  have h := symmetry n (n+1)
  rw [show n+(n+1) = 2*n+1 by omega] at h
  rw [choose,h,choose]
  omega

theorem off_step (n k : Nat) :
    choose (2*n+2) (k+2) = choose (2*n) k + 2 * choose (2*n) (k+1) + choose (2*n) (k+2) := by
  rw [choose,choose,choose]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega

theorem free_formula (n k : Nat) : free n k = choose (2*n) (n+k) := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    cases k with
    | zero =>
      rw [Nat.add_zero,free,ih,ih,Nat.add_zero,central_step]
    | succ k =>
      rw [free,ih,ih,ih,show n+1+(k+1) = n+k+2 by omega,off_step]
      simp only [Nat.add_assoc]

theorem one_away (n : Nat) : alive n 1 = choose (2*n) n + choose (2*n) (n+1) := by
  rw [reflection, image, image, free_formula, free_formula, Nat.zero_add, Nat.add_zero]


-- The count of words first absorbed at step n+1, starting at d+1.
theorem first_hit (n d : Nat) :
    4 * alive n (d+1) - alive (n+1) (d+1) =
      choose (2*n) (n+d) - choose (2*n) (n+(d+2)) := by
  rw [← free_formula,← free_formula,reflection,reflection,image_step]
  have p := show image n (d+1) = image n d + free n d + free n (d+1) by rw [image]
  have q := show image n (d+2) = image n (d+1) + free n (d+1) + free n (d+2) by rw [image]
  omega

/- The starting distance is h+1 and the number of required hits is r+1.
   This version restarts at distance one immediately on hitting zero.
   Any fixed physical delay between contacts is accounted for separately. -/
def renew : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n+1, 0, 0 => 2 * renew n 0 0 + renew n 1 0
  | n+1, 0, r+1 => renew n 0 r + 2 * renew n 0 (r+1) + renew n 1 (r+1)
  | n+1, h+1, r => renew n h r + 2 * renew n (h+1) r + renew n (h+2) r

theorem renewal (n h r : Nat) : renew n h r = alive n (h+r+1) := by
  induction n generalizing h r with
  | zero => rfl
  | succ n ih =>
    cases h with
    | zero =>
      cases r with
      | zero =>
        rw [renew,ih,ih,alive,alive,Nat.zero_add,Nat.zero_add]
      | succ r =>
        rw [renew,ih,ih,ih,alive]
        simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 r, Nat.reduceAdd]
        rw [show 1 + (r + 2) = r + 3 by omega]
    | succ h =>
      rw [renew,ih,ih,ih,alive]
      simp only [Nat.add_assoc, Nat.add_comm 1 r, Nat.add_comm 2 r, Nat.reduceAdd]

theorem renewal_image (n h r : Nat) : renew n h r = image n (h+r+1) := by
  rw [renewal,reflection]

-- Form the image sum directly from binomial coefficients.
def binomSum (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => binomSum n d + choose (2*n) (n+d) + choose (2*n) (n+(d+1))

theorem image_formula (n d : Nat) : image n d = binomSum n d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [image, ih, free_formula, free_formula, binomSum]

theorem all_restarts (n h r : Nat) : renew n h r = binomSum n (h+r+1) := by
  rw [renewal_image, image_formula]

end LazyWalk
end Cursorless
