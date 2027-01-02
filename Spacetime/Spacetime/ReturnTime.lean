module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time to a stationary local receipt

History positions run from 0 to D. The phase convention is ψ_j=(-i)^j r_j.
The real no-click generator acts as
(Kr)_j = g(r_{j-1}-r_{j+1}) - (γ/2) [j=D] r_j
with missing neighbors omitted. We certify the local entries of
KR + R Kᵀ = -|0⟩⟨0|, and compute the trace of R exactly. The dynamical
identification of R with the integral of surviving occupation, including
the decay argument, is in the manuscript.
-/

noncomputable section
namespace ReturnTime

/-- Integrated surviving occupation in the real gauge. Only indices ≤ D are used. -/
def R (g γ : ℝ) (D i j : ℕ) : ℝ :=
  if i = j then 1 / γ + (if i = D then 0 else γ / (4*g^2))
  else if i+1 = j ∨ j+1 = i then 1 / (2*g) else 0

/-- Single row of K applied to a column of R. -/
def row (g γ : ℝ) (D i j : ℕ) : ℝ :=
  g * ((if i = 0 then 0 else R g γ D (i-1) j) -
       (if i = D then 0 else R g γ D (i+1) j)) -
     (if i = D then γ/2 else 0) * R g γ D i j

/-- The sum of a row contribution and its transpose. -/
def residual (g γ : ℝ) (D i j : ℕ) : ℝ :=
  row g γ D i j + row g γ D j i

variable {g γ : ℝ} {D i j : ℕ}

theorem symmetric (g γ : ℝ) (D i j : ℕ) : R g γ D i j = R g γ D j i := by
  by_cases he : i = j
  · subst j; rfl
  · simp [R, he, Ne.symm he, or_comm]

theorem diagonal (hg : 0 < g) (hc : 0 < γ) (hd : 0 < D) (hi : i ≤ D) :
    residual g γ D i i = if i = 0 then -1 else 0 := by
  by_cases hz : i = 0
  · subst i
    simp (disch := omega) only [residual, row, R, ite_eq_left, ite_eq_right, ite_true, or_true]
    field_simp
    ring
  by_cases he : i = D
  · subst i
    simp (disch := omega) only [residual, row, R, ite_eq_left, ite_eq_right, ite_true, or_true]
    field_simp
    ring
  · simp (disch := omega) only [residual, row, R, ite_eq_left, ite_eq_right, ite_true, or_true]
    ring

theorem firstOff (hg : 0 < g) (hc : 0 < γ) (hi : i + 1 ≤ D) :
    residual g γ D i (i + 1) = 0 := by
  by_cases he : i+1 = D
  · subst D
    by_cases hz : i = 0 <;> simp (disch := omega) only [residual, row, R, ite_eq_left, ite_eq_right, ite_true, or_true, true_or] <;>
      field_simp <;> ring
  · by_cases hz : i = 0 <;> simp (disch := omega) only [residual, row, R, ite_eq_left, ite_eq_right, ite_true, or_true, true_or] <;> ring

theorem secondOff (g γ : ℝ) (hi : i + 2 ≤ D) :
    residual g γ D i (i + 2) = 0 := by
  by_cases hz : i = 0 <;> by_cases he : i+2 = D <;>
    simp (disch := omega) only [residual, row, R, ite_eq_left, ite_eq_right, ite_true, true_or] <;> ring

theorem farOff (g γ : ℝ) (h : i + 2 < j) (hj : j ≤ D) :
    residual g γ D i j = 0 := by
  by_cases hz : i = 0 <;> by_cases he : j = D <;>
    simp (disch := omega) only [residual, row, R, ite_eq_left, ite_eq_right] <;> ring

theorem inOrder (hg : 0 < g) (hc : 0 < γ) (hd : 0 < D) (hj : j ≤ D)
    (h : i ≤ j) :
    residual g γ D i j = if i = 0 ∧ j = 0 then -1 else 0 := by
  by_cases h0 : j = i
  · subst j
    simpa using diagonal hg hc hd hj
  by_cases h1 : j = i+1
  · subst j
    simpa using firstOff hg hc hj
  by_cases h2 : j = i+2
  · subst j
    simpa using secondOff g γ hj
  · rw [ite_eq_right (show ¬(i=0 ∧ j=0) by omega)]
    exact farOff g γ (i := i) (by omega) hj

/-- Entrywise Lyapunov equation on every finite chain. -/
theorem lyapunov (hg : 0 < g) (hc : 0 < γ) (hd : 0 < D)
    (hi : i ≤ D) (hj : j ≤ D) :
    residual g γ D i j = if i = 0 ∧ j = 0 then -1 else 0 := by
  rcases Nat.le_total i j with hij|hji
  · exact inOrder hg hc hd hj hij
  · have hc' := inOrder hg hc hd hi hji
    rw [residual, add_comm, ← residual]
    simpa only [and_comm] using hc'

theorem normalization (g : ℝ) (hc : 0 < γ) (D : ℕ) :
    γ * R g γ D D D = 1 := by
  simp [R, hc.ne']

def duration (g γ : ℝ) (D : ℕ) : ℝ := ∑ i ∈ Finset.range (D+1), R g γ D i i

theorem trace (g γ : ℝ) (D : ℕ) :
    duration g γ D = (D+1:ℝ) / γ + D*γ/(4*g^2) := by
  have hs : (∑ i ∈ Finset.range D, R g γ D i i) =
      ∑ _i ∈ Finset.range D, (1/γ + γ/(4*g^2)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [R, (Finset.mem_range.mp hi).ne]
  rw [duration, Finset.sum_range_succ, hs, Finset.sum_const, Finset.card_range]
  simp [R]
  ring

theorem constantRate (g : ℝ) (D : ℕ) :
    duration g (2*g) D = (2*D+1:ℝ)/(2*g) := by
  rw [trace]
  by_cases h : g = 0
  · simp [h]
  field_simp
  ring

end ReturnTime

#print axioms ReturnTime.symmetric
#print axioms ReturnTime.diagonal
#print axioms ReturnTime.firstOff
#print axioms ReturnTime.secondOff
#print axioms ReturnTime.farOff
#print axioms ReturnTime.inOrder
#print axioms ReturnTime.lyapunov
#print axioms ReturnTime.normalization
#print axioms ReturnTime.trace
#print axioms ReturnTime.constantRate
