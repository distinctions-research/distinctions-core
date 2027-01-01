module

public import Distinctions.Fifty.Recurrence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

/-!
# Zero-error randomized audits with expected cost

The tape space is an arbitrary probability space. Each tape determines a
finite decision tree, with no uniform bound on its depth across tapes.
For each supported permutation, the tree must be permitted and correct
almost surely. The exceptional set can depend on the permutation.

The identity input alone already forces the deterministic optimum almost
surely. Integrating this inequality gives the same optimum for worst-case
expected cost. Costs take values in the extended nonnegative reals so the
argument covers infinite expectations.
-/

noncomputable section
namespace Distinctions.Fifty
open Filter MeasureTheory
open scoped ENNReal

namespace Adaptive

variable {α β Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {D : Finset α} {allowed : α → β → Prop}
  {read : β → α → Bool} {T : Ω → Tree α β} {k : ℕ}

/-- Correct and permitted on almost every tape, separately for each input. -/
def ZeroError (μ : Measure Ω) (D : Finset α) (allowed : α → β → Prop)
    (read : β → α → Bool) (T : Ω → Tree α β) : Prop :=
  ∀ π, Supported D π → ∀ᵐ ω ∂μ, Tree.Permitted D allowed (T ω) ∧
    (Tree.answer read π (T ω) = true ↔ π = 1)

/-- Finitely many input permutations allow a common full-measure set. -/
theorem ZeroError.simultaneous (h : ZeroError μ D allowed read T) :
    ∀ᵐ ω ∂μ, Tree.Permitted D allowed (T ω) ∧ Tree.Correct read D (T ω) := by
  haveI := finite_supported D
  have hall : ∀ᵐ ω ∂μ, ∀ π : {π : Equiv.Perm α // Supported D π},
      Tree.Permitted D allowed (T ω) ∧
      (Tree.answer read π.val (T ω) = true ↔ π.val = 1) :=
    eventually_all.mpr fun π => h π.val π.property
  exact hall.mono fun _ hω =>
    ⟨(hω ⟨1,fun _ _ => rfl⟩).1,fun π hπ => (hω ⟨π,hπ⟩).2⟩

/-- A legal correct tree yields a deterministic budget equal to the
length of its identity trace. The fixed audit stops on disagreement. -/
theorem identity_budget {t : Tree α β} (hp : Tree.Permitted D allowed t)
    (hc : Tree.Correct read D t) :
    (Tree.path read 1 t).length ∈ Budgets D allowed read :=
  budget_iff_trace.mpr ⟨_,Tree.legal_path hp read 1,Tree.identifies_path hc,le_rfl⟩

theorem ZeroError.identity_lower_ae (h : ZeroError μ D allowed read T)
    (hk : IsLeast (Budgets D allowed read) k) :
    ∀ᵐ ω ∂μ, k ≤ (Tree.path read 1 (T ω)).length :=
  h.simultaneous.mono fun _ hω => hk.2 (identity_budget hω.1 hω.2)

/-- The order of operations matters. First average over the tapes on
a fixed input permutation, then take the supremum over inputs. -/
def expected (μ : Measure Ω) (read : β → α → Bool) (T : Ω → Tree α β)
    (π : Equiv.Perm α) : ℝ≥0∞ :=
  ∫⁻ ω, ((Tree.path read π (T ω)).length : ℝ≥0∞) ∂μ

def worstExpected (μ : Measure Ω) (D : Finset α) (read : β → α → Bool)
    (T : Ω → Tree α β) : ℝ≥0∞ :=
  ⨆ π : {π : Equiv.Perm α // Supported D π}, expected μ read T π.val

/-- Attained values, with measurable path lengths up to null sets.
There is no boundedness or integrability condition. -/
def expectedCosts (μ : Measure Ω) (D : Finset α) (allowed : α → β → Prop)
    (read : β → α → Bool) : Set ℝ≥0∞ :=
  {r | ∃ T, ZeroError μ D allowed read T ∧
    (∀ π, Supported D π → AEMeasurable (fun ω => (Tree.path read π (T ω)).length) μ) ∧
    worstExpected μ D read T = r}

variable [IsProbabilityMeasure μ]

theorem ZeroError.identity_expected_lower (h : ZeroError μ D allowed read T)
    (hk : IsLeast (Budgets D allowed read) k) :
    (k : ℝ≥0∞) ≤ expected μ read T 1 := by
  calc
    _ = ∫⁻ _ : Ω, (k : ℝ≥0∞) ∂μ := by rw [lintegral_const,measure_univ,mul_one]
    _ ≤ _ := lintegral_mono_ae ((h.identity_lower_ae hk).mono fun _ hω => Nat.cast_le.mpr hω)

/-- The existence of a zero-error auditor alone supplies a deterministic
optimum. Its worst-case budget is at most the randomized expected cost
on the unchanged input. -/
theorem ZeroError.derandomize (h : ZeroError μ D allowed read T) :
    ∃ k : ℕ, IsLeast (Budgets D allowed read) k ∧ (k : ℝ≥0∞) ≤ expected μ read T 1 := by
  classical
  obtain ⟨ω,hp,hc⟩ := h.simultaneous.exists
  have hne : ∃ n, n ∈ Budgets D allowed read := ⟨_,identity_budget hp hc⟩
  have hmin : IsLeast (Budgets D allowed read) (Nat.find hne) := Nat.isLeast_find hne
  exact ⟨_,hmin,h.identity_expected_lower hmin⟩

theorem ZeroError.worst_lower (h : ZeroError μ D allowed read T)
    (hk : IsLeast (Budgets D allowed read) k) :
    (k : ℝ≥0∞) ≤ worstExpected μ D read T :=
  (h.identity_expected_lower hk).trans
    (le_iSup (fun π : {π : Equiv.Perm α // Supported D π} =>
      expected μ read T π.val) ⟨1,fun _ _ => rfl⟩)

/-- Exact zero-error worst expected cost on every probability space. -/
theorem expected_min (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hk : IsLeast (Budgets D allowed read) k) :
    IsLeast (expectedCosts μ D allowed read) (k : ℝ≥0∞) := by
  constructor
  · obtain ⟨t,hp,hc,hl⟩ := hk.1
    have h : ZeroError μ D allowed read (fun _ => t) :=
      fun π hπ => Eventually.of_forall fun _ => ⟨hp,hc π hπ⟩
    refine ⟨_,h,fun _ _ => aemeasurable_const,le_antisymm ?_ (h.worst_lower hk)⟩
    apply iSup_le
    intro π
    rw [expected,lintegral_const,measure_univ,mul_one]
    exact Nat.cast_le.mpr (hl π.val π.property)
  · rintro _ ⟨T,h,_,rfl⟩
    exact h.worst_lower hk

/-- Threshold form, including instruments incapable of identifying the
table. A randomized audit with worst expected cost at most r exists iff
a deterministic audit with worst-case probe count at most r exists. -/
theorem expected_budget_iff (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℝ≥0∞) :
    (∃ cost ∈ expectedCosts μ D allowed read, cost ≤ r) ↔
    (∃ k ∈ Budgets D allowed read, (k : ℝ≥0∞) ≤ r) := by
  classical
  constructor
  · rintro ⟨_,⟨T,hT,_,rfl⟩,hle⟩
    obtain ⟨k,hk,_⟩ := hT.derandomize
    exact ⟨k,hk.1,(hT.worst_lower hk).trans hle⟩
  · rintro ⟨k,hk,hle⟩
    have hne : ∃ n, n ∈ Budgets D allowed read := ⟨k,hk⟩
    have hmin : IsLeast (Budgets D allowed read) (Nat.find hne) := Nat.isLeast_find hne
    exact ⟨_,(expected_min μ hmin).1,(Nat.cast_le.mpr (hmin.2 hk)).trans hle⟩

end Adaptive
open Adaptive

variable {Ω : Type*} [MeasurableSpace Ω]

def expectedPrices (μ : Measure Ω) (vs : List ℕ) :=
  expectedCosts μ active (fun _ v => v ∈ vs) Nat.testBit

/-- Both parity prices and both quadratic prices survive zero-error
randomization, even when only the expected number of probes is charged. -/
theorem expected_prices (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsLeast (expectedPrices μ (affine easy)) 64 ∧
    IsLeast (expectedPrices μ (affine hard)) 65 ∧
    IsLeast (expectedPrices μ (masks (quadratic easy))) 36 ∧
    IsLeast (expectedPrices μ (masks (quadratic hard))) 36 := by
  obtain ⟨he,hh,hqe,hqh⟩ := adaptive_prices
  simpa only [Nat.cast_ofNat] using And.intro (expected_min μ he)
    ⟨expected_min μ hh,expected_min μ hqe,expected_min μ hqh⟩

end Distinctions.Fifty
