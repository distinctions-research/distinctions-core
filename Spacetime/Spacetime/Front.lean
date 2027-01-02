module

public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Front

/-- O=00, L=10, R=01, B=11. -/
inductive Q where
  | O | L | R | B
  deriving DecidableEq, Fintype

open Q

def xor : Q → Q → Q
  | O, x => x
  | x, O => x
  | L, R | R, L => B
  | L, B | B, L => R
  | R, B | B, R => L
  | _, _ => O

inductive A where
  | idle | exchange | left | right | forward | backward
  deriving DecidableEq, Fintype

open A

def act : A → Q → Q
  | _, O => O
  | idle, x => x
  | exchange, L => R
  | exchange, R => L
  | exchange, B => B
  | left, L => L
  | left, R => B
  | left, B => R
  | right, L => B
  | right, R => R
  | right, B => L
  | forward, L => R
  | forward, R => B
  | forward, B => L
  | backward, L => B
  | backward, R => L
  | backward, B => R

def table (o l r b : Q) : Q → Q
  | O => o
  | L => l
  | R => r
  | B => b

def distinct (o l r b : Q) : Prop :=
  o ≠ l ∧ o ≠ r ∧ o ≠ b ∧ l ≠ r ∧ l ≠ b ∧ r ≠ b

instance (o l r b : Q) : Decidable (distinct o l r b) := by
  unfold distinct
  infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem all_tables : ∀ o l r b : Q, distinct o l r b →
    ∃ a : A, ∀ x y : Q,
      xor (table o l r b x) (table o l r b y) = act a (xor x y) := by
  decide +kernel

theorem differences (u : Q → Q) (hu : Function.Injective u) :
    ∃ a : A, ∀ x y : Q, xor (u x) (u y) = act a (xor x y) := by
  have h : distinct (u O) (u L) (u R) (u B) :=
    ⟨hu.ne (by decide),hu.ne (by decide),hu.ne (by decide),
      hu.ne (by decide),hu.ne (by decide),hu.ne (by decide)⟩
  obtain ⟨a,ha⟩ := all_tables _ _ _ _ h
  refine ⟨a,?_⟩
  have he : table (u O) (u L) (u R) (u B) = u := by
    funext x
    cases x <;> rfl
  rwa [he] at ha

theorem linear_actions : ∀ a x y, act a (xor x y) =
    xor (act a x) (act a y) := by decide

theorem action_injective : ∀ a x y, act a x = act a y → x = y := by decide

theorem affine (u : Q → Q) (hu : Function.Injective u) :
    ∃ a : A, ∀ x, u x = xor (u O) (act a x) := by
  obtain ⟨a,ha⟩ := differences u hu
  have cancel : ∀ x y : Q, xor x (xor x y) = y := by decide
  refine ⟨a,fun x => ?_⟩
  have h := ha O x
  change xor (u O) (u x) = act a x at h
  rw [← h, cancel]

def mirror : A → A
  | left => right
  | right => left
  | forward => backward
  | backward => forward
  | a => a

theorem port_swap : ∀ a x, act exchange (act a (act exchange x)) =
    act (mirror a) x := by decide

theorem distinct_actions : ∀ a b, (∀ x, act a x = act b x) → a = b := by decide


noncomputable section

def pair : Bool → Bool → Q
  | false, false => O
  | true, false => L
  | false, true => R
  | true, true => B

def bit (x : Bool) : ℝ := if x then 1 else 0

def second : Q → ℝ
  | R | B => 1
  | _ => 0

/-- Jumps in W times the front coordinate minus h times the bit just behind.
The outer, inner and preceding bonds ring independently at unit rate. -/
def outer (W h : ℝ) (y : Bool) : Q → ℝ
  | R => W + h * bit y
  | B => W + h * (bit y - 1)
  | _ => 0

def inner (W h : ℝ) (z y : Bool) : Q → ℝ
  | L => -W + h * (bit y - bit z)
  | R => h * bit y
  | B => h * (bit y - 1)
  | O => 0

def jump (W h : ℝ) (z y : Bool) (u : A) : ℝ :=
  outer W h y (act u L) + inner W h z y (act u (pair y true)) +
    h * (bit y - second (act u (pair z y)))

def drift (i a b c W h : ℝ) (z y : Bool) : ℝ :=
  let j := jump W h z y
  i * j idle + a * j exchange + b/2 * (j left + j right) +
    c/2 * (j forward + j backward)

/-- These formulas include arbitrary mass on the idle difference action. -/
theorem local_drift (i a b c W h : ℝ) (z y : Bool) :
    drift i a b c W h z y =
      if y then
        W * (a + c/2) + h * (if z then a+b+3*c/2 else 2*a+b+2*c)
      else
        W * ((b+c)/2) - h * (if z then 2*a+3*b/2+5*c/2 else b+c) := by
  cases y <;> cases z <;>
    simp [drift, jump, outer, inner, pair, bit, second, act] <;> ring

def scale (a b c : ℝ) := 7*a + 5*b + 5*c

theorem bound (i a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (z y : Bool) :
    scale a b c * ((b+c)/5) ≤ drift i a b c (scale a b c) b z y := by
  rw [local_drift]
  cases y <;> cases z <;> simp [scale] <;>
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

theorem correction (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    b ≤ scale a b c / 5 := by
  unfold scale
  linarith

/-- No scalar one-bit correction can raise the uniform lower bound
above 1/5 at unit shear rate. -/
theorem shear_ceiling (h r : ℝ)
    (uniform : ∀ z y, r ≤ drift 0 0 1 0 1 h z y) : r ≤ 1/5 := by
  have h₀ := uniform true false
  have h₁ := uniform true true
  rw [local_drift] at h₀ h₁
  simp at h₀ h₁
  linarith

end
end Front


#print axioms Front.all_tables
#print axioms Front.differences
#print axioms Front.linear_actions
#print axioms Front.action_injective
#print axioms Front.affine
#print axioms Front.port_swap
#print axioms Front.distinct_actions
#print axioms Front.local_drift
#print axioms Front.bound
#print axioms Front.correction
#print axioms Front.shear_ceiling
