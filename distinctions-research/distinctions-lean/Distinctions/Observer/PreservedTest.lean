module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A successor's sharp test limits each operation of the current reader

The reader has finitely many outputs. Ignoring the label, the sum of
output probabilities must preserve the successor's test up to ε. We only
require the two one-sided estimates on inputs for which that test is
certain. The squared commutator bound then holds on every superposition.
-/

namespace Distinctions.Observer.PreservedTest

open Finset

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

/-- Idempotence and orthogonal splitting specify a sharp test. -/
structure Sharp (P : E →ₗ[𝕜] E) : Prop where
  idem : ∀ x, P (P x) = P x
  split : ∀ x, ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2

variable {P : E →ₗ[𝕜] E} (K : ι → E →ₗ[𝕜] E)

/-- Probability after the output label is forgotten. -/
noncomputable def afterTest (P : E →ₗ[𝕜] E) (x : E) : ℝ :=
  ∑ i, ‖P (K i x)‖ ^ 2

omit [Fintype ι] in
/-- The total failure on a superposition separates exactly into two
wrong-sector probabilities. -/
theorem commutator_split (h : Sharp P) (x : E) (i : ι) :
    ‖K i (P x) - P (K i x)‖ ^ 2 =
      ‖K i (P x) - P (K i (P x))‖ ^ 2 + ‖P (K i (x - P x))‖ ^ 2 := by
  have hb := h.split (K i (P x) - P (K i x))
  rw [map_sub, h.idem] at hb
  rw [map_sub, map_sub, norm_sub_rev (P (K i x))]
  rw [show K i (P x) - P (K i x) - (P (K i (P x)) - P (K i x)) =
    K i (P x) - P (K i (P x)) by abel] at hb
  exact hb.symm.trans (add_comm _ _)

/-- No factor of two is needed. The leakage terms occupy orthogonal
sectors and the two extreme inputs have complementary weights. -/
theorem leakage_bound (h : Sharp P) {ε : ℝ}
    (ht : ∀ x, ∑ i, ‖K i x‖ ^ 2 = ‖x‖ ^ 2)
    (yes : ∀ x, P x = x → ‖x‖ ^ 2 - afterTest K P x ≤ ε * ‖x‖ ^ 2)
    (no : ∀ x, P x = 0 → afterTest K P x ≤ ε * ‖x‖ ^ 2) (x : E) :
    ∑ i, ‖K i (P x) - P (K i x)‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
  have hu : ∑ i, ‖K i (P x) - P (K i (P x))‖ ^ 2 =
      ‖P x‖ ^ 2 - afterTest K P (P x) := by
    rw [eq_sub_iff_add_eq, afterTest, ← sum_add_distrib, ← ht (P x)]
    exact sum_congr rfl fun i _ => (add_comm _ _).trans (h.split _)
  have hy := yes (P x) (h.idem x)
  have hn := no (x - P x) (by rw [map_sub, h.idem, sub_self])
  simp only [commutator_split K h, sum_add_distrib, hu]
  exact (add_le_add hy hn).trans_eq (by rw [← mul_add, h.split])

/-- The test can be checked without inspecting the outcome label. -/
theorem disturbance (h : Sharp P) {ε : ℝ}
    (ht : ∀ x, ∑ i, ‖K i x‖ ^ 2 = ‖x‖ ^ 2)
    (he : ∀ x, |afterTest K P x - ‖P x‖ ^ 2| ≤ ε * ‖x‖ ^ 2) (x : E) :
    ∑ i, ‖K i (P x) - P (K i x)‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
  apply leakage_bound K h ht _ _ x
  · intro y hy
    have hy' := (abs_le.mp (he y)).1
    rw [hy] at hy'
    linarith
  · intro y hy
    simpa [hy] using (abs_le.mp (he y)).2

/-- Exact preservation forces every output operator to commute with P. -/
theorem commutes (h : Sharp P) (ht : ∀ x, ∑ i, ‖K i x‖ ^ 2 = ‖x‖ ^ 2)
    (he : ∀ x, afterTest K P x = ‖P x‖ ^ 2) (i : ι) (x : E) :
    K i (P x) = P (K i x) := by
  have hb := disturbance K h (ε := 0) ht (by simp [he]) x
  rw [zero_mul] at hb
  have hn := single_le_sum
    (f := fun j => ‖K j (P x) - P (K j x)‖ ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (hn.trans hb) (sq_nonneg _))))

/-- With total probability preserved, componentwise commutation also
suffices to preserve the successor's test. -/
theorem preserves_iff (h : Sharp P) (ht : ∀ x, ∑ i, ‖K i x‖ ^ 2 = ‖x‖ ^ 2) :
    (∀ x, afterTest K P x = ‖P x‖ ^ 2) ↔ ∀ i x, K i (P x) = P (K i x) := by
  refine ⟨commutes K h ht, ?_⟩
  intro he x
  simpa only [afterTest, ← he] using ht (P x)

end Distinctions.Observer.PreservedTest
