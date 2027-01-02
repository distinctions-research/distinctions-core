module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Blind sign contrast for an arbitrary finite list of real mode weights. -/
namespace Join17.Signs
noncomputable section

def avg : List ℝ → ℝ → (ℝ → ℝ) → ℝ
  | [], x, f => f x
  | w :: ws, x, f => (avg ws (x+w) f + avg ws (x-w) f) / 2

def mass : List ℝ → ℝ
  | [] => 0
  | w :: ws => w^2 + mass ws

theorem mass_nonneg (ws : List ℝ) : 0 ≤ mass ws := by
  induction ws with
  | nil => simp [mass]
  | cons w ws ih => exact add_nonneg (sq_nonneg _) ih

theorem second (ws : List ℝ) (x : ℝ) :
    avg ws x (fun u => u^2) = x^2 + mass ws := by
  induction ws generalizing x with
  | nil => simp [avg, mass]
  | cons w ws ih =>
    rw [avg, ih, ih, mass]
    ring

theorem fourth (ws : List ℝ) (x : ℝ) :
    avg ws x (fun u => u^4) ≤ x^4 + 6*x^2*mass ws + 3*(mass ws)^2 := by
  induction ws generalizing x with
  | nil => simp [avg, mass]
  | cons w ws ih =>
    rw [avg, mass]
    linarith only [ih (x+w), ih (x-w), sq_nonneg (w^2)]

theorem upper (ws : List ℝ) (x a : ℝ) :
    2*a*avg ws x abs ≤ avg ws x (fun u => u^2) + a^2 := by
  induction ws generalizing x with
  | nil =>
    simp only [avg]
    have h := sq_nonneg (|x|-a)
    rw [sub_sq, sq_abs] at h
    linarith
  | cons w ws ih =>
    rw [avg, avg]
    linarith only [ih (x+w), ih (x-w)]

theorem lower (ws : List ℝ) (x a : ℝ) (ha : 0 ≤ a) :
    3*a^2*avg ws x (fun u => u^2) ≤
      avg ws x (fun u => u^4) + 2*a^3*avg ws x abs := by
  induction ws generalizing x with
  | nil =>
    simp only [avg]
    have h : 0 ≤ |x| * (|x|+2*a) * (|x|-a)^2 := by positivity
    have id : |x| * (|x|+2*a) * (|x|-a)^2 =
        (|x|^2)^2-3*a^2*|x|^2+2*a^3*|x| := by ring
    rw [id, sq_abs] at h
    linarith
  | cons w ws ih =>
    rw [avg, avg, avg]
    linarith only [ih (x+w), ih (x-w)]

theorem contrast (ws : List ℝ) :
    Real.sqrt (mass ws / 3) ≤ avg ws 0 abs ∧ avg ws 0 abs ≤ Real.sqrt (mass ws) := by
  have nq := mass_nonneg ws
  have ub := upper ws 0 (avg ws 0 abs)
  rw [second] at ub
  have b : (avg ws 0 abs)^2 ≤ mass ws := by linarith
  refine ⟨?_, (le_abs_self _).trans ?_⟩
  · by_cases z : mass ws = 0
    · rw [z] at b
      have c : avg ws 0 abs = 0 := by nlinarith
      simp [z, c]
    have qp : 0 < mass ws := lt_of_le_of_ne nq (Ne.symm z)
    let a := Real.sqrt (mass ws / 3)
    have ap : 0 < a := by unfold a; positivity
    have qa : mass ws = 3*a^2 := by
      unfold a
      rw [Real.sq_sqrt (by positivity)]
      ring
    have lb := lower ws 0 (3*a) (by positivity)
    have f := fourth ws 0
    rw [second, qa] at lb
    rw [qa] at f
    apply le_of_mul_le_mul_left _ (show 0 < 54*a^3 by positivity)
    change 54*a^3 * a ≤ _
    linarith only [lb, f]
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt b

#print axioms second
#print axioms fourth
#print axioms contrast
end
end Join17.Signs
