module

public import Std

@[expose] public section

/- When Survival Requires Reuse. Finite station lemmas inherited from When Repair Falls Behind.
   The rate and probability proofs are written mathematics. -/
namespace Circulation
abbrev Four := Bool × Bool × Bool × Bool

def hit (p q x y : Bool) : Four :=
  let h := p ^^ x ^^ y
  (h, q, x ^^ y ^^ h ^^ q, y)

def unhit (h q a y : Bool) : Four :=
  let x := a ^^ y ^^ h ^^ q
  (h ^^ y ^^ x, q, x, y)

def feed (f : Bool → Bool → Bool → Bool → Four) (u : Four) :=
  f u.1 u.2.1 u.2.2.1 u.2.2.2

def fixAndTap (wrong p q x w : Bool) : Four :=
  let a := x ^^ p
  let b := w ^^ p
  let z := p ^^ (a ^^ q) ^^ wrong
  (z,q,a ^^ z,b ^^ z)

theorem hit_inverse (p q x y : Bool) :
    feed unhit (hit p q x y) = (p,q,x,y) := by
  cases p <;> cases q <;> cases x <;> cases y <;> rfl

theorem mismatch (p x y : Bool) :
    hit p p x y = (p ^^ x ^^ y,p,false,y) := by
  cases p <;> cases x <;> cases y <;> rfl

theorem taps_reverse (p q x w e : Bool) :
    feed (fixAndTap e) (fixAndTap e p q x w) = (p,q,x,w) := by
  cases p <;> cases q <;> cases x <;> cases w <;> cases e <;> rfl

theorem truthful (p x y e : Bool) :
    fixAndTap e (p ^^ x ^^ y) p false false =
    (p ^^ e,p,(x ^^ y) ^^ e,(x ^^ y) ^^ e) := by
  cases p <;> cases x <;> cases y <;> cases e <;> rfl

abbrev Port := Bool × Bool × Bool × Bool × Bool
def meet (t : Port) : Port :=
  let (w,a,l,r,b) := t
  let d := w ^^ a ^^ l
  (w ^^ d,a,l ^^ d,r ^^ d,b)
theorem meet_reverse (w a l r b : Bool) :
    meet (meet (w,a,l,r,b)) = (w,a,l,r,b) := by
  cases w <;> cases a <;> cases l <;> cases r <;> cases b <;> rfl
theorem insert (w a b : Bool) :
    meet (w,a,a,b,b) = (false,a,a ^^ w,b ^^ w,b) := by
  cases w <;> cases a <;> cases b <;> rfl
theorem both_read (w a b : Bool) :
    (a ^^ (a ^^ w)) = w ∧ ((b ^^ w) ^^ b) = w := by
  cases w <;> cases a <;> cases b <;> decide
theorem old_read (w a b : Bool) :
    (((a ^^ w) ^^ (b ^^ w)) ^^ b) = a ∧
    ((a ^^ (a ^^ w)) ^^ (b ^^ w)) = b := by
  cases w <;> cases a <;> cases b <;> decide

theorem reversed {α : Type} (S E : α → α)
    (hs : ∀ x, S (S x) = x) (he : ∀ x, E (E x) = x) (x : α) :
    let T := E ∘ S
    S (T (S (T x))) = x := by
  simp [Function.comp_def,hs,he]



abbrev Tri := Bool × Bool × Bool
def major (a b c : Bool) := (a && b) || (b && c) || (a && c)
def offers (z : Tri) : Tri :=
  let (a,b,c) := z
  (a || b,b || c,c || a)
def encode (z : Tri) : Tri × Tri :=
  let (a,b,c) := z
  let u := a ^^ b
  let v := b ^^ c
  if major a b c then ((u,u,false),(v,v,false)) else
    ((u,!u,v),(u,!u,v))
def rebuild (h u v : Bool) : Tri :=
  let b := h ^^ (u && v)
  (b ^^ u,b,b ^^ v)
def readOne (x : Tri) : Tri :=
  let (l,r,c) := x
  if l==r then (true,true,true) else offers (rebuild false l c)
def both (x y : Tri) : Tri :=
  if x.1==x.2.1 then rebuild true x.1 y.1 else rebuild false x.1 x.2.2
def again (x : Tri) (t : Bool) : Tri :=
  (x.1,x.2.1, if x.1==x.2.1 then t else x.2.2)
theorem return_exact (a b c : Bool) :
    let (l,r) := encode (a,b,c)
    (l.1 == l.2.1) = major a b c ∧
    (major a b c = true → l.2.2 = false ∧ r.2.2 = false) ∧
    ((l.1 ^^ l.2.1) ^^ (r.1 ^^ r.2.1)) = false ∧ l.2.2 = r.2.2 := by
  cases a <;> cases b <;> cases c <;> decide
theorem independent_reads (a b c t w : Bool) :
    let z : Tri := (a,b,c)
    let (l,r) := encode z
    readOne (again l t) = offers z ∧ readOne (again r w) = offers z ∧
    both (again l t) (again r w) = z := by
  cases a <;> cases b <;> cases c <;> cases t <;> cases w <;> decide
theorem seven (a b c d h u v w : Bool) (e : (((a ^^ b) ^^ (c ^^ d)) ^^ ((h ^^ u) ^^ (v ^^ w))) = false) :
    a = b ^^ ((c ^^ d) ^^ ((h ^^ u) ^^ (v ^^ w))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases h <;> cases u <;>
    cases v <;> cases w <;> (first | rfl | contradiction)

def letter (n : Nat) : Tri :=
  if n.testBit 3 then (n.testBit 2,n.testBit 1,n.testBit 0) else (false,false,false)
def number (z : Tri) :=
  let (a,b,c) := z
  a.toNat + b.toNat + c.toNat
def counts (p : Bool) :=
  (List.range 4).map fun k => ((List.range 16).filter fun n =>
    let d := number (offers (letter n))
    (if p then d else min d 2) == k).length
set_option maxHeartbeats 1000000
theorem full_law : counts true = [9,0,3,4] := by decide
theorem no_return : counts false = [9,0,7,0] := by decide
theorem marked_mass : ((List.range 16).filter fun n =>
    let (a,b,c) := letter n
    major a b c && c).length = 3 := by decide
theorem half (a b : Nat) : 16*b < 14*b+4*a ↔ b < 2*a := by omega
-- Integer Chernoff certificates. Count 48 per thousand all returns, 19 marked.
theorem all_decay : (14*6+4)^1000 * 6^48 < (16*6)^1000 := by decide +kernel
theorem marked_decay : (15*10+3)^1000 * 10^19 < (16*10)^1000 := by decide +kernel
end Circulation
