module

public import Std

@[expose] public section

/- When a Record Becomes a Successor. Station, gate invariants, mask counts,
   and finite lattice tests. Imported station lemmas from When Repair Falls Behind.
   Infinite-process, optimization and asymptotic results are written proofs. -/
namespace Successor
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


-- Borrowing the client does not alter either control bit, even for invalid inputs.
theorem unchanged (p q x y a l r b : Bool) :
    let h := hit p q x y
    let w := (meet (y,a,l,r,b)).1
    let out := fixAndTap false h.1 q h.2.2.1 w
    out.1 = p ∧ out.2.1 = q := by
  cases p <;> cases q <;> cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem cyclic (b c z w : Bool) :
    (((b ^^ z) ^^ b) || (c ^^ (c ^^ w))) = (z || w) := by
  cases b <;> cases c <;> cases z <;> cases w <;> decide

def signals (v i : Nat) := v.testBit 3 && v.testBit i
def ask (v i : Nat) (link : Bool) :=
  signals v i || (link && signals v ((i+1)%3))
def mask (v : Nat) (link : Bool) : Nat :=
  (if ask v 0 link then 1 else 0) +
  (if ask v 1 link then 2 else 0) +
  (if ask v 2 link then 4 else 0)
def hist (link : Bool) :=
  (List.range 8).map fun m => ((List.range 16).filter fun x => mask x link == m).length
theorem private_counts : hist false = [9,1,1,1,1,1,1,1] := by decide
theorem shared_counts : hist true = [9,0,0,1,0,1,1,4] := by decide
theorem critical (a b : Nat) :
    16*b < 12*b + 6*a ↔ 2*b < 3*a := by omega

-- Globally translate by one each step. Each position occupies one of 16 slots.
def choices : List (Nat × Nat) := [(0,9),(3,1),(5,1),(6,1),(7,4)]
def row (s w : Nat) (g : Nat → Nat) : Nat :=
  match w with
  | 0 => g 0
  | k+1 =>
    let add := fun m => row (s/2) k (fun t => g (m ||| (2*t)))
    if s%2 == 0 then 16 * add 0 else
      ((choices.map fun pair => pair.2 * add pair.1)).sum
def count (s : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => s%2 + count (s/2) w
def mass (s w : Nat) : Nat → Nat
  | 0 => count s w
  | n+1 => row s w (fun v => mass v (w+2) n)

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
/-- Carry the output prefix explicitly. A row of width w now uses
one mask and a shift, instead of building a tower of closures. -/
def runRow (s : Nat) (g : Nat → Nat) (a i : Nat) : Nat → Nat
  | 0 => g a
  | w+1 =>
    let next := fun m : Nat => runRow (s/2) g (a ||| (m <<< i)) (i+1) w
    if s%2 == 0 then 16 * next 0 else
      9 * next 0 + next 3 + next 5 + next 6 + 4 * next 7

theorem row_general (s w : Nat) (g : Nat → Nat) (a i : Nat) :
    row s w (fun t => g (a ||| (t <<< i))) = runRow s g a i w := by
  induction w generalizing s a i with
  | zero => simp [row,runRow]
  | succ w ih =>
    rw [row,runRow]
    have step (m : Nat) :
        row (s/2) w (fun t => g (a ||| ((m ||| (2*t)) <<< i))) =
        runRow (s/2) g (a ||| (m <<< i)) (i+1) w := by
      rw [← ih]
      simp only [Nat.shiftLeft_or_distrib,Nat.or_assoc,Nat.shiftLeft_succ_inside]
    simp only [step,choices,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.one_mul,Nat.add_assoc]

def dynamic (s w : Nat) : Nat → Nat
  | 0 => count s w
  | n+1 => runRow s (fun v => dynamic v (w+2) n) 0 0 w

theorem dynamic_correct (s w n : Nat) : mass s w n = dynamic s w n := by
  induction n generalizing s w with
  | zero => rfl
  | succ n ih =>
    rw [mass,dynamic,← row_general]
    simp only [Nat.shiftLeft_zero,Nat.zero_or,ih]


theorem one : mass 1 1 1 = 18 := by decide
theorem two : mass 1 1 2 * 2048 = 2169 * 16^4 := by
  rw [dynamic_correct]
  decide +kernel
theorem three : mass 1 1 3 * 8388608 = 8058249 * 16^9 := by
  rw [dynamic_correct]
  decide +kernel
theorem contraction : mass 1 1 3 < 16^9 := by
  have h := three
  omega
theorem positive_certificate :
    40*163*81 + 40*3160*2 = 3*3160*81 + 40*163*2 ∧
    163*100 > 5*3160 := by decide
end Successor

namespace Reclaim
-- The first four symbols identify singletons. Symbols 4,5 split the four remaining letters.
def code (z : Nat) : Nat × Nat :=
  match z with
  | 0 => (0,0)
  | 1 => (1,1)
  | 2 => (2,2)
  | 4 => (3,3)
  | 3 => (4,4)
  | 5 => (4,5)
  | 6 => (5,4)
  | _ => (5,5)
def read (d : Nat) : Nat :=
  match d with
  | 0 => 0
  | 1 => 5
  | 2 => 3
  | 3 => 6
  | _ => 7
def recover (l r : Nat) : Nat :=
  match l,r with
  | 0,_ => 0
  | 1,_ => 1
  | 2,_ => 2
  | 3,_ => 4
  | 4,4 => 3
  | 4,_ => 5
  | 5,4 => 6
  | _,_ => 7
theorem disjoint : ∀ z : Fin 8,
    let (l,r) := code z.val
    l < 6 ∧ r < 6 ∧ read l = Successor.mask (8+z.val) true ∧
    read r = read l ∧ recover l r = z.val := by decide
theorem first_capacity :
    6 > 2^2 ∧ 6^2 > 2^5 ∧ 2^7 < 6^3 ∧ 6^3 ≤ 2^8 ∧
    2^20 < 6^8 ∧ 6^8 ≤ 2^21 := by decide
end Reclaim
