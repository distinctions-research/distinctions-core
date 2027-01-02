module

public import Spacetime.RecordAddress

/-! Finite lag experiment for C08, The Age of a Record p. 18.
For each age t, K t s is the probability of reading s. A common envelope
(e.g. the traces of measurement effects) costs at most d. The indexing
table is Latin, as for cyclic shifts. Masses below are scaled by the
number of ages. No quantum trace inequality or continuum limit is assumed
proved by this file. -/
@[expose] public section
noncomputable section
namespace Distinctions.AgeBudget
open Finset
variable {I : Type} [Fintype I]

def mass (K : I → I → ℝ) (shift : I → I → I) (r : I) :=
  ∑ t, K t (shift t r)

theorem lag_cap (K : I → I → ℝ) (shift : I → I → I)
    (trace : I → ℝ) (d : ℝ) (dom : ∀ t s, K t s ≤ trace s)
    (budget : ∑ s, trace s ≤ d)
    (col : ∀ r, Function.Bijective (fun t => shift t r)) (r : I) :
    mass K shift r ≤ d := by
  calc
    _ ≤ ∑ t, trace (shift t r) := sum_le_sum fun t _ => dom t _
    _ = ∑ s, trace s := Equiv.sum_comp (Equiv.ofBijective _ (col r)) trace
    _ ≤ d := budget

theorem total_mass (K : I → I → ℝ) (shift : I → I → I)
    (law : ∀ t, ∑ s, K t s = 1)
    (row : ∀ t, Function.Bijective (shift t)) :
    ∑ r, mass K shift r = (Fintype.card I : ℝ) := by
  unfold mass
  rw [sum_comm]
  have h (t : I) : ∑ r, K t (shift t r) = 1 :=
    (Equiv.sum_comp (Equiv.ofBijective _ (row t)) (K t)).trans (law t)
  simp [h]

/-- A dual bound for any score threshold, including ties. -/
theorem threshold (p g : I → ℝ) (d a : ℝ)
    (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ d) :
    ∑ i, p i * g i ≤ a * (∑ i, p i) + d * ∑ i, max (g i - a) 0 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (le_max_left (g i - a) 0) (lo i)
  have k := mul_le_mul_of_nonneg_right (hi i) (le_max_right (g i - a) 0)
  linarith

/-- Filling all scores strictly above the threshold and none below it is
optimal, even with a partially filled tied level. -/
theorem fill (p q g : I → ℝ) (d a : ℝ) (eq : ∑ i, p i = ∑ i, q i)
    (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ d)
    (full : ∀ i, a < g i → q i = d) (empty : ∀ i, g i < a → q i = 0) :
    ∑ i, p i * g i ≤ ∑ i, q i * g i := by
  apply (threshold p g d a lo hi).trans
  rw [eq, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rcases lt_trichotomy (g i) a with h | h | h
  · rw [empty i h, max_eq_right (sub_nonpos.mpr h.le)]
    simp
  · rw [h]; simp [mul_comm]
  · rw [full i h, max_eq_left (sub_nonneg.mpr h.le)]
    exact le_of_eq (by ring)

/-- Conditional bias bound in units of total mass. The signal inequality
is an input. The cap and normalization follow from the experiment. -/
theorem bias_bound (K : I → I → ℝ) (shift : I → I → I)
    (trace g : I → ℝ) (d a β : ℝ) (pos : ∀ t s, 0 ≤ K t s)
    (law : ∀ t, ∑ s, K t s = 1) (dom : ∀ t s, K t s ≤ trace s)
    (budget : ∑ s, trace s ≤ d)
    (row : ∀ t, Function.Bijective (shift t))
    (col : ∀ r, Function.Bijective (fun t => shift t r))
    (signal : β^2 * Fintype.card I ≤ ∑ r, mass K shift r * g r) :
    β^2 * Fintype.card I ≤ a * Fintype.card I + d * ∑ r, max (g r - a) 0 := by
  have h := threshold (mass K shift) g d a (fun _ => sum_nonneg fun t _ => pos t _)
    (lag_cap K shift trace d dom budget col)
  rw [total_mass K shift law row] at h
  exact signal.trans h

/-- A two-age clock with one unit of trace. A constant reader saturates
the exact-hit cap. Dropping column injectivity counts that same outcome
twice even though each row is a permutation. -/
theorem repeated_column :
    let K := fun (_t s : Bool) => if s then (0 : ℝ) else 1
    (∀ t, ∑ s, K t s = 1) ∧
    (∀ t s, K t s ≤ K false s) ∧
    mass K (fun t r => t ^^ r) false = 1 ∧
    (∀ t : Bool, Function.Bijective (fun r : Bool => (fun _ : Bool => r) t)) ∧
    mass K (fun _ r => r) false = 2 := by
  intro K
  simp [K, mass, show (fun r : Bool => r) = id from rfl]

end Distinctions.AgeBudget
