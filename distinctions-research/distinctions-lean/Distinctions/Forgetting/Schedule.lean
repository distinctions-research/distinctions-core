module

public import Distinctions.Forgetting.Reset

@[expose] public section

/-!
# Cumulative loss under repeated conditional replacement

Kernels and reports may vary from one step to the next. The same
reference law is stationary for every kernel. Support is propagated
by construction, including when the reference has zero entries.
-/
noncomputable section
namespace Distinctions.FiniteProbInfo.Law
open Finset

variable {Ω Γ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Γ] [DecidableEq Γ]

structure Schedule (Q : Law Ω) (Γ : Type*) where
  kernel : ℕ → Ω → Law Ω
  report : ℕ → Ω → Γ
  stationary : ∀ i, Q.step (kernel i) = Q

namespace Schedule
variable {Q : Law Ω} (A : Schedule Q Γ) (p : {P : Law Ω // P.Supported Q})

def advance (a : {P : Law Ω // P.Supported Q}) (i : ℕ) :
    {P : Law Ω // P.Supported Q} :=
  let b := a.val.step (A.kernel i)
  let hb := a.val.step_stationary Q _ a.property (A.stationary i)
  ⟨b.refresh Q (A.report i) hb, b.refresh_supported Q (A.report i) hb⟩

def run : ℕ → {P : Law Ω // P.Supported Q}
  | 0 => p
  | n+1 => A.advance (run n) n

def remaining (i : ℕ) := (A.run p i).val.kl Q (A.run p i).property

def transportLoss (i : ℕ) := A.remaining p i -
  ((A.run p i).val.step (A.kernel i)).kl Q
    ((A.run p i).val.step_stationary Q _ (A.run p i).property (A.stationary i))

def resetLoss (i : ℕ) := ((A.run p i).val.step (A.kernel i)).hidden Q (A.report i)
  ((A.run p i).val.step_stationary Q _ (A.run p i).property (A.stationary i))

theorem single (i : ℕ) :
    A.remaining p i - A.remaining p (i+1) = A.transportLoss p i + A.resetLoss p i ∧
    0 ≤ A.transportLoss p i ∧ 0 ≤ A.resetLoss p i := by
  have h := (A.run p i).val.reset_cost Q _ (A.report i) (A.run p i).property (A.stationary i)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem budget (n : ℕ) :
    p.val.kl Q p.property = A.remaining p n +
      (∑ i ∈ range n, A.transportLoss p i) + ∑ i ∈ range n, A.resetLoss p i := by
  induction n with
  | zero => simp [remaining,run]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    linarith [(A.single p n).1]

theorem no_loss (n : ℕ) :
    A.remaining p n = p.val.kl Q p.property ↔
    ∀ i < n, A.transportLoss p i = 0 ∧ A.resetLoss p i = 0 := by
  have ht := fun i (_ : i ∈ range n) => (A.single p i).2.1
  have hr := fun i (_ : i ∈ range n) => (A.single p i).2.2
  rw [A.budget p n]
  constructor
  · intro he i hi
    have ha := sum_nonneg ht
    have hb := sum_nonneg hr
    exact ⟨(sum_eq_zero_iff_of_nonneg ht).mp (by linarith) i (mem_range.mpr hi),
      (sum_eq_zero_iff_of_nonneg hr).mp (by linarith) i (mem_range.mpr hi)⟩
  · intro he
    rw [sum_eq_zero fun i hi => (he i (mem_range.mp hi)).1,
      sum_eq_zero fun i hi => (he i (mem_range.mp hi)).2, add_zero, add_zero]

end Schedule
end Distinctions.FiniteProbInfo.Law
