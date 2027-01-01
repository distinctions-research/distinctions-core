module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A small univariate certificate checker

Dense integer coefficients in ascending order, with no trimming. This
keeps arithmetic reducible in the kernel. A positive constant coefficient
and nonnegative tail suffice for strict positivity on the nonnegative ray.
-/

namespace Distinctions.Formation.Barrier

abbrev Poly := List ℤ

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def scale (a : ℤ) (p : Poly) := p.map fun b => a * b

def sub (p q : Poly) := add p (scale (-1) q)

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

def diff : Poly → Poly
  | [] => []
  | _ :: p => add p (0 :: diff p)

def positive : Poly → Bool
  | [] => false
  | a :: p => decide (0 < a) && p.all fun b => decide (0 ≤ b)

noncomputable def ev : Poly → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * ev p x

theorem ev_pos {p : Poly} (hp : positive p = true) {x : ℝ} (hx : 0 ≤ x) : 0 < ev p x := by
  have nonneg (q : Poly) (h : ∀ b ∈ q, 0 ≤ b) : 0 ≤ ev q x := by
    induction q with
    | nil => simp [ev]
    | cons a q ih =>
      rw [ev]
      exact add_nonneg (Int.cast_nonneg.mpr (h a (by simp)))
        (mul_nonneg hx (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))
  cases p with
  | nil => simp [positive] at hp
  | cons a p =>
    simp [positive, List.all_eq_true] at hp
    rw [ev]
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr hp.1) (mul_nonneg hx (nonneg _ hp.2))

@[simp] theorem ev_add (p q : Poly) (x : ℝ) : ev (add p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [add, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add, ev]
    | cons b q => simp [add, ev, ih]; ring

@[simp] theorem ev_scale (a : ℤ) (p : Poly) (x : ℝ) : ev (scale a p) x = a * ev p x := by
  induction p with
  | nil => simp [scale, ev]
  | cons b p ih =>
    change ev (a*b :: scale a p) x = _
    simp [ev, ih]
    ring

@[simp] theorem ev_sub (p q : Poly) (x : ℝ) : ev (sub p q) x = ev p x - ev q x := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem ev_mul (p q : Poly) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul, ev]
  | cons a p ih => simp [mul, ev, ih]; ring

theorem ev_diff (p : Poly) (x : ℝ) : HasDerivAt (ev p) (ev (diff p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    change HasDerivAt (fun y => (a : ℝ) + y * ev p y) _ x
    simpa [diff, ev] using (hasDerivAt_const x (a : ℝ)).add ((hasDerivAt_id' x).mul ih)

def cross (p q : Poly) := sub (mul (diff p) q) (mul p (diff q))

noncomputable def ratio (p q : Poly) (x : ℝ) := ev p x / ev q x

theorem ratio_deriv (p q : Poly) (x : ℝ) (hq : ev q x ≠ 0) :
    deriv (ratio p q) x = ev (cross p q) x / ev q x ^ 2 := by
  simpa [ratio, cross] using ((ev_diff p x).div (ev_diff q x) hq).deriv

end Distinctions.Formation.Barrier
