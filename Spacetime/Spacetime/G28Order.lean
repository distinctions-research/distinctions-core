module

public import Spacetime.Triangles

/-! G28, strict control on page 7. The active bond has two double states
at each end and eight split states. The two bits of a split identify the
double reached on each side, the third bit identifies the color on the
left. The signed comparison below already drops frozen and reflected
rows killed by the first bond. No time average is used. -/
@[expose] public section
noncomputable section
namespace G28
inductive Site where
  | left (i : Bool)
  | right (i : Bool)
  | split (s l r : Bool)
  deriving DecidableEq
open Site

def flip : Site → Site
  | left i => right i
  | right i => left i
  | split s l r => split s r l

def bond (g : ℝ) (v : Site → ℝ) : Site → ℝ
  | left l => 4*g*v (left l) - (v (split false l false) + v (split false l true) +
      v (split true l false) + v (split true l true))
  | right r => 4*g*v (right r) - (v (split false false r) + v (split false true r) +
      v (split true false r) + v (split true true r))
  | split s l r => 2*g*v (split s l r) - (v (left l) + v (right r))

theorem commute (g : ℝ) (v : Site → ℝ) (i : Site) :
    bond g (v ∘ flip) i = bond g v (flip i) := by cases i <;> simp [flip,bond,add_comm]

def seed (i : Site) : ℝ := if i = split false false false then 1 else 0

theorem moments (g : ℝ) (n : ℕ) (i : Site) :
    (bond g)^[n] seed (flip i) = (bond g)^[n] seed i := by
  induction n generalizing i with
  | zero => cases i <;> simp [flip,seed,and_comm]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← commute]
    rw [show ((bond g)^[n] seed ∘ flip) = (bond g)^[n] seed from funext ih]

theorem cancellation (g : ℝ) (n : ℕ) :
    (bond g)^[n] seed (split false true false) -
    (bond g)^[n] seed (split false false true) = 0 :=
  sub_eq_zero.mpr (moments g n (split false false true))

/-- Only a double at the middle site can activate the second bond.
The complement switches the slot convention from B to A. -/
def out (g : ℝ) (l r : Bool) : Site → ℝ :=
  bond g (fun i => match i with
    | left a => bond g (fun j => if j = split false l r then 1 else 0) (right (!a))
    | _ => 0)

def gram (g : ℝ) (l r : Bool) : ℝ :=
  let x := out g false false
  let y := out g l r
  ∑ a : Bool, (x (left a)*y (left a) + x (right a)*y (right a) +
    ∑ s : Bool, ∑ b : Bool, x (split s a b)*y (split s a b))

theorem joint (g : ℝ) :
    (gram g false true - gram g true false)/3 = -(4/3)*(4*g^2+1) := by
  simp [gram,out,bond]
  ring

theorem separated (g : ℝ) :
    (gram g false true - gram g true false)/3 ≤ -(4/3) := by
  rw [joint]; nlinarith [sq_nonneg g]
end G28
