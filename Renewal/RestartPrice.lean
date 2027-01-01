module

public import Flux

@[expose] public section

/-!
# Broken ambiguities needed to revive silent workloads

The finite marked graph is certified locally. A revision preserves
the counting measure and the pending set. Spokes are counted once
from their nonpending endpoint. Edges between pending vertices are
counted in both orders.
-/
namespace RestartPrice
open Seed
variable {V : Type}

theorem swap (xs ys : List V) (f : V → V → Int) :
    S xs (fun x => S ys (f x)) = S ys (fun y => S xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have e (g : V → Int) : S [] g = 0 := rfl
    simp only [e,sum_const,Int.mul_zero]
  | cons x xs ih =>
    rw [sum_cons,ih]
    simp only [sum_cons, sum_add]

def mark (p : Bool) : Int := if p then 1 else 0

theorem pos (p : Bool) : 0 ≤ mark p := by cases p <;> decide

theorem positive (xs : List V) (p : V → Bool) :
    0 ≤ S xs (fun x => mark (p x)) := by
  have h := sum_le xs (f:=fun _ => 0) (g:=fun x => mark (p x)) (fun x _ => pos _)
  simpa only [sum_const,Int.mul_zero] using h

def grant (p : Bool) (e : V → Bool) (x : V) := p && e x

theorem atmost (xs : List V) {p : Bool} {m : Int} (e : V → Bool)
    (h : p → S xs (fun x => mark (e x)) ≤ m) :
    S xs (fun x => mark (p && e x)) ≤ m*mark p := by
  cases p
  · simp [mark,sum_const]
  · simpa [mark] using h rfl

structure Graph (V : Type) where
  xs : List V
  edge : V → V → Bool
  pending : V → Bool
  active : V → Bool
  empty : V → Bool
  symm : ∀ x y, edge x y = edge y x
  due : ∀ x, pending x → active x

variable (G : Graph V)

def spoke (x y : V) := !G.pending x && G.pending y && G.edge x y
def link (x y z : V) := spoke G x y && spoke G x z && G.edge y z
def degree (x : V) := S G.xs (fun y => mark (spoke G x y))
def around (x : V) := S G.xs (fun y => S G.xs (fun z => mark (link G x y z)))

theorem symmetric (x y z : V) : link G x y z = link G x z y := by
  unfold link
  rw [G.symm y z,Bool.and_comm (spoke G x y)]

structure Local : Prop where
  count : ∀ x, G.pending x = false →
    degree G x = if G.empty x then 0 else 8
  active : ∀ x, G.active x → G.empty x = false
  free : ∀ x y z, G.active x → link G x y z = false
  mixed : ∀ x, G.active x = false → G.empty x = false → around G x = 16
  fan : ∀ x y, S G.xs (fun z => mark (link G x y z)) ≤ 2
  shared : ∀ y z, S G.xs (fun x => mark (link G x y z)) ≤ 8

structure Revision where
  F : V → V
  inv : ∀ f : V → Int, S G.xs (fun x => f (F x)) = S G.xs f
  preserve : ∀ x, G.pending (F x) = G.pending x

variable (r : Revision G)

def revives (x : V) := !G.active x && G.active (r.F x)
def zero (x : V) := revives G r x && G.empty x
def one (x : V) := revives G r x && !G.empty x
def left (x y : V) := spoke G x y && !(spoke G (r.F x) (r.F y))
def gained (x y : V) := !spoke G x y && spoke G (r.F x) (r.F y)
def broken (y z : V) :=
  G.pending y && G.pending z && G.edge y z && !G.edge (r.F y) (r.F z)
def budget (x : V) := S G.xs (fun y => mark (left G r x y))
def new (x : V) := S G.xs (fun y => mark (gained G r x y))
def B1 := S G.xs (budget G r)
def twiceB2 := S G.xs (fun y => S G.xs (fun z => mark (broken G r y z)))
def R0 := S G.xs (fun x => mark (zero G r x))
def R1 := S G.xs (fun x => mark (one G r x))
def paid (x : V) := S G.xs (fun y => mark (one G r x && left G r x y))
def charge (x : V) := S G.xs fun y => S G.xs fun z =>
  mark (broken G r y z && link G x y z)

theorem balance (x : V) :
    new G r x - budget G r x = degree G (r.F x) - degree G x := by
  have h : (fun y => mark (gained G r x y) - mark (left G r x y)) =
      fun y => mark (spoke G (r.F x) (r.F y)) - mark (spoke G x y) := by
    funext y
    unfold gained left
    cases spoke G x y <;> cases spoke G (r.F x) (r.F y) <;> decide
  unfold new budget degree
  rw [← sum_sub,h,sum_sub,r.inv (fun y => mark (spoke G (r.F x) y))]

theorem total_gain : S G.xs (new G r) = B1 G r := by
  have h : (fun x => new G r x - budget G r x) =
      fun x => degree G (r.F x) - degree G x := funext (balance G r)
  have a := congrArg (S G.xs) h
  rw [sum_sub,sum_sub,r.inv] at a
  unfold B1
  omega

theorem reserve (a : Local G) (x : V) :
    8 * mark (zero G r x) + paid G r x ≤ new G r x := by
  have gain := positive G.xs (gained G r x)
  have cost := positive G.xs (left G r x)
  change 0 ≤ new G r x at gain
  change 0 ≤ budget G r x at cost
  unfold zero paid one
  cases e : revives G r x
  · simpa [mark,sum_const] using gain
  · have p := Bool.and_eq_true _ _ |>.mp e
    have f : G.active x = false := by simpa using p.1
    have u : G.pending x = false := by
      cases b : G.pending x
      · rfl
      · have t := G.due x b; simp [f] at t
    have d := balance G r x
    rw [a.count x u,a.count (r.F x) (by rw [r.preserve,u]),a.active _ p.2] at d
    cases h : G.empty x
    · simp [h] at d
      simp only [Bool.not_false, Bool.true_and]
      change 8 * mark false + budget G r x ≤ _
      unfold mark; simp; omega
    · simp [h] at d
      simp [mark,sum_const]; omega

theorem allocated (a : Local G) : 8 * R0 G r + S G.xs (paid G r) ≤ B1 G r := by
  have u := sum_le G.xs (f:=fun x => 8*mark (zero G r x)+paid G r x)
    (g:=new G r) (fun x _ => reserve G r a x)
  rw [sum_add,sum_mul,total_gain] at u
  exact u

def debit (x y z : V) :=
  mark ((one G r x && left G r x y) && link G x y z)

theorem cover (a : Local G) (x y z : V) :
    mark (one G r x && link G x y z) ≤ debit G r x y z + debit G r x z y +
    mark (broken G r y z && link G x y z) := by
  unfold debit
  rw [symmetric G x z y]
  by_cases b : one G r x && link G x y z
  · have p := (Bool.and_eq_true _ _).mp b
    have q := (Bool.and_eq_true _ _).mp p.1
    have w := ((Bool.and_eq_true _ _).mp q.1).2
    have k := (Bool.and_eq_true _ _).mp p.2
    have yz := (Bool.and_eq_true _ _).mp k.1
    have py := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp yz.1).1).2
    have pz := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp yz.2).1).2
    have e := a.free (r.F x) (r.F y) (r.F z) w
    rw [p.1,p.2]
    unfold left broken
    rw [yz.1,yz.2,py,pz,k.2]
    unfold link at e
    cases c : spoke G (r.F x) (r.F y) <;>
      cases d : spoke G (r.F x) (r.F z) <;>
      cases j : G.edge (r.F y) (r.F z) <;> first | decide | simp [c,d,j] at e
  · rw [show (one G r x && link G x y z) = false by simpa using b]
    exact Int.add_nonneg (Int.add_nonneg (pos _) (pos _)) (pos _)

theorem paid_bound (a : Local G) (x : V) :
    S G.xs (fun y => S G.xs (debit G r x y)) ≤ 2*paid G r x := by
  unfold paid
  rw [← sum_mul]
  exact sum_le _ (fun y _ => atmost G.xs (link G x y) (fun _ => a.fan _ _))

theorem rev_links (a : Local G) (x : V) :
    S G.xs (fun y => S G.xs (fun z => mark (one G r x && link G x y z))) =
      16*mark (one G r x) := by
  cases h : one G r x
  · simp [mark,sum_const]
  · have p := (Bool.and_eq_true _ _).mp h
    have q := (Bool.and_eq_true _ _).mp p.1
    have e := a.mixed x (by simpa using q.1) (by simpa using p.2)
    simpa [around,mark] using e

theorem at_center (a : Local G) (x : V) :
    16*mark (one G r x) ≤ 4*paid G r x + charge G r x := by
  let f := fun y z => mark (one G r x && link G x y z)
  let g := fun y z => mark (broken G r y z && link G x y z)
  have p := sum_le G.xs (f:=fun y => S G.xs (f y))
    (g:=fun y => S G.xs fun z => debit G r x y z + debit G r x z y + g y z)
    (fun y _ => sum_le G.xs (fun z _ => cover G r a x y z))
  unfold f at p
  simp only [sum_add,rev_links G r a] at p
  rw [← swap G.xs G.xs (debit G r x)] at p
  have d := paid_bound G r a x
  unfold charge g at *
  omega

theorem shared_bound (a : Local G) :
    S G.xs (charge G r) ≤ 8*twiceB2 G r := by
  unfold charge twiceB2
  rw [swap G.xs G.xs (fun x y => S G.xs fun z => mark (broken G r y z && link G x y z)),
    ← sum_mul]
  apply sum_le
  intro y _
  rw [swap G.xs G.xs (fun x z => mark (broken G r y z && link G x y z)),← sum_mul]
  apply sum_le
  intro z _
  exact atmost _ (fun x => link G x y z) (fun _ => a.shared y z)

theorem mixed_bound (a : Local G) :
    16*R1 G r ≤ 4*S G.xs (paid G r) + 8*twiceB2 G r := by
  have p := sum_le G.xs (f:=fun x => 16*mark (one G r x))
    (g:=fun x => 4*paid G r x + charge G r x) (fun x _ => at_center G r a x)
  rw [sum_mul,sum_add,sum_mul] at p
  exact Int.le_trans p (Int.add_le_add_left (shared_bound G r a) _)

/-- With B₂ the unordered count this says
8 R₀ + R₁ ≤ B₁ + B₂. If no pending edge breaks,
8 R₀ + 4 R₁ ≤ B₁. The counts do not include nonpending pairs. -/
theorem price (a : Local G) :
    2*(8*R0 G r + R1 G r) ≤ 2*B1 G r + twiceB2 G r ∧
    (twiceB2 G r = 0 → 8*R0 G r + 4*R1 G r ≤ B1 G r) := by
  have p := mixed_bound G r a
  have q := allocated G r a
  have k : 0 ≤ S G.xs (paid G r) := by
    rw [← show S G.xs (fun _ => 0) = 0 by rw [sum_const,Int.mul_zero]]
    exact sum_le _ (fun x _ => positive _ (fun y => one G r x && left G r x y))
  omega

end RestartPrice
