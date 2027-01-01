module

public import Std

@[expose] public section

/- When Repair Falls Behind. Formal parts: station gates, tile, time reversal,
   exact four-lane counting recursions, and finite-window arithmetic.
   Information inequalities and Hamiltonian reduction are written proofs. -/
namespace Current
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

-- Sum of successful masses of the two possible load classes.
-- For each tick the low class has 128 possibilities. In the high class
-- the hypothesis of no exterior leaves 16 distinct possibilities.
def good : Nat → Nat
| 0 => 1
| t+1 => 128*good t + 16*good t

theorem closed_count (t : Nat) : good t = 144^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [good,ih,Nat.pow_succ, Nat.mul_comm _ 144]
    omega

def total (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total r n + r n

theorem cost_sum (n : Nat) (l r : Nat → Nat)
    (gap : ∀ j, 96*n + 1 + l j ≤ r j + l (j+1)) :
    ∀ t, (96*n + 1)*t + l 0 ≤ total r t + l t := by
  intro t
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [total,Nat.mul_succ]
    have h := gap t
    omega
end Current
