module

public import Std

@[expose] public section

/-!
Six labels at the finite front, without the attached leads.
Edges 0,1,2 are physical pairs (0,1), (1,2), (2,0).
-/
namespace ReturnHome.Triangle14

set_option maxHeartbeats 3000000
abbrev D := Fin 3
abbrev Node := Fin 22
abbrev Tags := Nat × Nat × Nat

def hop (a b : Nat) : Option (Nat × Nat) :=
  match a,b with
  | 0,0 => some (1,1) | 1,1 => some (0,0)
  | 1,0 => some (2,3) | 2,3 => some (1,0)
  | 0,1 => some (3,2) | 3,2 => some (0,1)
  | 1,3 => some (0,4) | 0,4 => some (1,3)
  | 3,1 => some (4,0) | 4,0 => some (3,1)
  | 0,2 => some (1,5) | 1,5 => some (0,2)
  | 2,0 => some (5,1) | 5,1 => some (2,0)
  | _,_ => none

def contact (e : D) : Tags → Option Tags
  | (a,b,c) =>
    if e = 0 then (hop a b).map (fun p => (p.1,p.2,c))
    else if e = 1 then (hop b c).map (fun p => (a,p.1,p.2))
    else (hop c a).map (fun p => (p.2,b,p.1))

theorem unordered_pair : ∀ i j : Fin 6,
    hop j.val i.val = (hop i.val j.val).map Prod.swap := by decide

def layer (n : Node) : Nat :=
  if n.val = 0 then 0 else if n.val < 4 then 1 else 2 + (n.val-4)/6

def start (n : Node) : D :=
  if n.val < 4 then Fin.ofNat 3 (n.val-1) else Fin.ofNat 3 (n.val-4)

def oddArm (n : Node) : Bool := decide ((n.val-4)%6 ≥ 3)

def roles : Nat → Tags
  | 0 => (0,0,0) | 1 => (1,1,0) | 2 => (1,2,3)
  | 3 => (0,2,4) | _ => (1,5,4)

def place (r : D) (o : Bool) : Tags → Tags
  | (a,b,c) =>
    let x := if o then b else a
    let y := if o then a else b
    if r = 0 then (x,y,c) else if r = 1 then (c,x,y) else (y,c,x)

def tags (n : Node) : Tags := place (start n) (oddArm n) (roles (layer n))

def edgeB (r : D) (o : Bool) : D := if o then r-1 else r+1
def edgeC (r : D) (o : Bool) : D := if o then r+1 else r-1

/-- The proposed finite tree. The first layer is indexed by the first edge,
then each layer lists three choices for each of the two continuations. -/
def walk (n : Node) (e : D) : Option Node :=
  let r := start n
  let o := oddArm n
  match layer n with
  | 0 => some (Fin.ofNat 22 (1+e.val))
  | 1 => if e=r then some 0 else
      some (Fin.ofNat 22 (4+r.val+if e = r+1 then 0 else 3))
  | 2 => if e = edgeB r o then some (Fin.ofNat 22 (1+r.val))
      else if e = edgeC r o then some (n+6) else none
  | 3 => if e = edgeC r o then some (n-6) else if e = r then some (n+6) else none
  | _ => if e = r then some (n-6) else none

theorem distinct : ∀ i j : Node, tags i = tags j → i = j := by decide

/-- Complete adjacency check on all 22 nodes, including failed contacts. -/
theorem full_front : ∀ (i : Node) (e : D),
    contact e (tags i) = (walk i e).map tags := by decide

def parentEdge (n : Node) : D :=
  if layer n = 2 then edgeB (start n) (oddArm n)
  else if layer n = 3 then edgeC (start n) (oddArm n)
  else start n

def parent (n : Node) : Node := (walk n (parentEdge n)).getD 0

theorem root : ∀ i : Node, layer i = 0 ↔ i = 0 := by decide

theorem descends : ∀ i : Node, i ≠ 0 →
    layer (parent i) + 1 = layer i ∧ walk i (parentEdge i) = some (parent i) := by decide

/-- Every present edge has an inverse and is the unique parent edge of its
higher endpoint. This also excludes parallel edges with different names. -/
theorem tree : ∀ (i : Node) (e : D),
    let j := (walk i e).getD 0
    walk i e ≠ none → walk j e = some i ∧
      ((layer j + 1 = layer i ∧ e = parentEdge i) ∨
       (layer i + 1 = layer j ∧ e = parentEdge j)) := by decide

def up (i : Node) (e : D) : Nat :=
  match walk i e with
  | none => 0
  | some j => if layer i < layer j then 1 else 0

theorem branching : ∀ i : Node, up i 0 + up i 1 + up i 2 =
    (match layer i with
    | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 1 | _ => 0) := by decide

def leaf (r : D) (o : Bool) : Node := Fin.ofNat 22 (16+r.val+if o then 3 else 0)

theorem paths : ∀ (r : D) (o : Bool),
    let n := leaf r o
    layer n = 4 ∧ start n = r ∧ oddArm n = o ∧
    walk 0 r = some (n-15-(if o then 3 else 0)) ∧
    walk (n-15-(if o then 3 else 0)) (edgeB r o) = some (n-12) ∧
    walk (n-12) (edgeC r o) = some (n-6) ∧ walk (n-6) r = some n := by decide

theorem all_leaves : ∀ n : Node, layer n = 4 → leaf (start n) (oddArm n) = n := by decide

/-! Both plain and fermionic exchanges on the payload basis. -/
abbrev Column := Bool × Bool × Bool × Bool

def swap (fermion : Bool) (e : D) : Column → Column
  | (a,b,c,s) =>
    if e=0 then (b,a,c,s ^^ (fermion && a && b))
    else if e=1 then (a,c,b,s ^^ (fermion && b && c))
    else (c,b,a,s ^^ (fermion && c && a))

def rotate (o : Bool) : Column → Column
  | (a,b,c,s) => if o then (b,c,a,s) else (c,a,b,s)

theorem swap_inverse : ∀ (f : Bool) (e : D) (v : Column), swap f e (swap f e v) = v := by
  simp only [Prod.forall]
  decide

/-- The fermionic phases cancel on all six paths, for all payloads. -/
theorem transport : ∀ (f : Bool) (r : D) (o : Bool) (v : Column),
    swap f r (swap f (edgeC r o) (swap f (edgeB r o) (swap f r v))) = rotate o v := by
  simp only [Prod.forall]
  decide

def transported (f : Bool) (i : Node) (v : Column) : Column :=
  let r := start i
  let o := oddArm i
  let a := swap f r v
  let b := swap f (edgeB r o) a
  match layer i with
  | 0 => v
  | 1 => a
  | 2 => b
  | 3 => swap f (edgeC r o) b
  | _ => rotate o v

theorem parent_transport : ∀ (i : Node) (f : Bool) (v : Column), i ≠ 0 →
    swap f (parentEdge i) (transported f (parent i) v) = transported f i v := by
  simp only [Prod.forall]
  decide

/-- All walks, including arbitrarily many backtracks, carry the same
signed basis column to a given node. Here is the one-edge invariant. -/
theorem all_contacts (i j : Node) (e : D) (h : walk i e = some j) (f : Bool) (v : Column) :
    swap f e (transported f i v) = transported f j v := by
  have hh := tree i e
  simp only [h, Option.getD_some, reduceCtorEq, ne_eq, not_false_eq_true, true_implies] at hh
  obtain ⟨back,⟨hl,he⟩ | ⟨hl,he⟩⟩ := hh
  · have ni : i ≠ 0 := by
      intro iz
      have := (root i).mpr iz
      omega
    have pj : parent i = j := by rw [parent, ← he, h]; rfl
    have hp := parent_transport i f v ni
    rw [← he, pj] at hp
    rw [← hp, swap_inverse]
  · have nj : j ≠ 0 := by
      intro jz
      have := (root j).mpr jz
      omega
    have pi : parent j = i := by rw [parent, ← he, back]; rfl
    rw [he, ← pi]
    exact parent_transport j f v nj

def traverse (f : Bool) : List D → Node → Column → Option (Node × Column)
  | [], i, v => some (i,v)
  | e::es, i, v => (walk i e).bind (fun j => traverse f es j (swap f e v))

theorem all_walks (f : Bool) (es : List D) (i j : Node) (v w : Column)
    (h : traverse f es i (transported f i v) = some (j,w)) :
    w = transported f j v := by
  induction es generalizing i with
  | nil =>
    simp only [traverse, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2, h.1]
  | cons e es ih =>
    cases he : walk i e with
    | none => simp [traverse, he] at h
    | some k =>
      simp only [traverse, he, Option.bind_some, all_contacts i k e he] at h
      exact ih k h

/-- Color convention A=0 (tag 1), B=1 (leading tag), C=2 (tag 4). -/
def color (n : Nat) : D := if n=1 then 0 else if n=4 then 2 else 1
def slot (t : Tags) (i : D) := if i=0 then t.1 else if i=1 then t.2.1 else t.2.2

theorem leaf_frame : ∀ (r : D) (o : Bool) (i : D),
    color (slot (tags (leaf r o)) i) = if o then (r+1)-i else (-r)+i := by decide

#print axioms leaf_frame
#print axioms parent_transport
#print axioms all_contacts
#print axioms all_walks
#print axioms unordered_pair
#print axioms distinct
#print axioms full_front
#print axioms root
#print axioms descends
#print axioms tree
#print axioms branching
#print axioms paths
#print axioms all_leaves
#print axioms swap_inverse
#print axioms transport

end ReturnHome.Triangle14
