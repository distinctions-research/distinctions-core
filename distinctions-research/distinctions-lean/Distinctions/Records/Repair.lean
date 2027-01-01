module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Algebraic core of the renewal calculation.
`Y` is a logical phase difference and `D i` marks a fresh replacement.
The two-replacement erasure and the form of the between-event channel
are hypotheses. They are proved for the spin model in the paper.
-/
noncomputable section
namespace Distinctions.Repair

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]
variable (D : ι → Module.End K V) (Y : V) (U : ι → K → Module.End K V)
def gain (i j : ι) (a : K) := if j = i then (1:K) else 1-a

def weight (i : ι) : List (K × ι) → K
| [] => 1
| (a,j) :: xs => gain i j a * weight j xs

def finalSite (i : ι) : List (K × ι) → ι
| [] => i
| (_,j) :: xs => finalSite j xs

def follow (i : ι) : List (K × ι) → V → V
| [], v => v
| (a,j) :: xs, v => follow j xs (D j (U i a v))

variable (hDD : ∀ i j, D j (D i Y) = if j = i then D j Y else 0)
  (hU : ∀ i a, U i a (D i Y) = (1-a) • Y + a • D i Y)
include hDD hU
theorem one_step (i j : ι) (a c : K) :
    D j (U i a (c • D i Y)) = (c * gain i j a) • D j Y := by
  rw [map_smul, hU, map_smul, map_add, map_smul, map_smul, hDD, mul_smul]
  by_cases e : j = i
  · rw [if_pos e, ← add_smul, sub_add_cancel, gain, if_pos e]
  · rw [if_neg e, smul_zero, add_zero, gain, if_neg e]

theorem phase_along_path (i : ι) (xs : List (K × ι)) (c : K) :
    follow D U i xs (c • D i Y) =
      (c * weight i xs) • D (finalSite i xs) Y := by
  induction xs generalizing i c with
  | nil => simp [follow, weight, finalSite]
  | cons x xs ih =>
    rcases x with ⟨a,j⟩
    rw [follow, one_step D Y U hDD hU, ih, weight, mul_assoc]
    rfl

end Distinctions.Repair

namespace Distinctions.Balance

/- A recursion for occupation, with the ideal projector identity
as the induction invariant. Works in noncommutative rings. -/
variable {A : Type*} [Ring A]
def load (p : A) : List A → A → A
 | [], c => c
 | q :: rest, c => load q rest (q*c*q + (q - q*p*q))
def current (p : A) : List A → A
 | [] => p
 | q :: rest => current q rest

theorem occupation (p : A) (xs : List A) :
    load p xs p = current p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons q xs ih =>
    rw [load, add_sub_cancel, current, ih]

end Distinctions.Balance

namespace Distinctions.Return
variable {K : Type*} [Field K]
/-- Cross-effect of a write on an arriving probe. -/
theorem cross_effect (p r z : K) (hp : p ≠ 0) (hr : r ≠ 0) :
    1 - (1/p)/(1/(p - z^2/r)) = z^2/(p*r) := by
  rw [one_div (p - z^2/r), div_inv_eq_mul]
  field_simp
end Distinctions.Return

namespace Distinctions.Midpoint

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : V →ₗ[K] V →ₗ[K] K) (T R : Module.End K V) (x : V)

def iter (A : Module.End K V) (v : V) : ℕ → V
| 0 => v
| n+1 => A (iter A v n)

theorem split (A : Module.End K V)
    (h : ∀ v w, B (A v) w = B v (A w))
    (v w : V) (a b : ℕ) :
    B (iter A v a) (iter A w b) = B v (iter A w (a+b)) := by
  induction a generalizing b with
  | zero => simp [iter]
  | succ a ih =>
    rw [iter, h]
    change B (iter A v a) (iter A w (b+1)) = _
    rw [ih,Nat.succ_add,Nat.add_succ]

theorem compression_symm
    (t : ∀ v w, B (T v) w = B v (T w))
    (r : ∀ v w, B (R v) w = B v (R w)) :
    ∀ v w, B ((R*T*R) v) w = B v ((R*T*R) w) := by
  intro v w
  change B (R (T (R v))) w = B v (R (T (R w)))
  rw [r,t,r]

theorem middle (n : ℕ) (hx : R x = x)
    (hf : ∀ j < n, R (iter T x j) = iter T x j) :
    iter (R*T*R) x n = R (iter T x n) := by
  induction n with
  | zero => exact hx.symm
  | succ n ih =>
    rw [iter,ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))]
    change R (T (R (R (iter T x n)))) = _
    rw [hf n (Nat.lt_succ_self n), hf n (Nat.lt_succ_self n)]
    rfl

theorem cost (v : V)
    (r : ∀ u w, B (R u) w = B u (R w))
    (ri : ∀ w, R (R w) = R w) :
    B v v - B (R v) (R v) = B (v - R v) (v - R v) := by
  have h : B (R v) (R v) = B v (R v) := by rw [r,ri]
  simp only [map_sub,LinearMap.sub_apply,h,r]
  ring

theorem gap (n : ℕ) (hx : R x = x)
    (hf : ∀ j < n, R (iter T x j) = iter T x j)
    (t : ∀ v w, B (T v) w = B v (T w))
    (r : ∀ v w, B (R v) w = B v (R w))
    (ri : ∀ w, R (R w) = R w) :
    B x (iter T x (n+n)) - B x (iter (R*T*R) x (n+n)) =
      B (iter T x n - R (iter T x n)) (iter T x n - R (iter T x n)) := by
  rw [← split B T t x x n n,
      ← split B _ (compression_symm B T R t r) x x n n,
      middle T R x n hx hf, cost B R _ r ri]
end Distinctions.Midpoint
