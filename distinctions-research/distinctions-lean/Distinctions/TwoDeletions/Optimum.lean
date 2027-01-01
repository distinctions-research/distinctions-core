module

public import Distinctions.TwoDeletions.Simplex
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Two deletions, pp. 1–2. The external bound and its maximizer

Bai's statement supplies the value as a finite maximum. We prove the
optimizing argument below. The earlier asymptotic
estimate is due to Iarovikova, Kupavskii, Liu, Lobatskii and Shubin.
-/

namespace Distinctions.TwoDeletions
open Finset

def sizeAt (d m : ℕ) : ℕ := m + m.choose 2 * (d + 2 - m)

def optimum (d : ℕ) : ℕ := (2 * (d+2) + 2) / 3

def bound (d : ℕ) : ℕ := max (3 * (d+1)) (sizeAt d (optimum d))

/-- The `SetPair.vmax_three` proposition at rank d. The upstream proof
at commit a18b8cc uses Lean 4.37.1. This proposition is an argument, never
postulated in this project. The three fields of the local `Critical`
correspond to the fields of `SetPair.IsCritical` in the same order.

Source: XunDi Bai, Tuza set-pair formalization, Statements.lean. -/
def VmaxThree (d : ℕ) : Prop :=
  IsGreatest (criticalSizes d 3) ((Icc 2 (d+2)).sup (sizeAt d))

private theorem step {d m : ℕ} (hm : 2 ≤ m) (hm' : m < d+2) :
    (m < optimum d → sizeAt d m ≤ sizeAt d (m+1)) ∧
    (optimum d ≤ m → sizeAt d (m+1) ≤ sizeAt d m) := by
  let q := d + 2 - (m + 1)
  have hq : q + 1 = d+2-m := by unfold q; omega
  have hq' : q + (m+1) = d+2 := by unfold q; omega
  have hb : m.choose 2 * 2 = m * (m-1) := by
    simpa using Nat.choose_succ_right_eq m 1
  unfold sizeAt optimum
  rw [← hq, Nat.choose_succ_succ' m 1, Nat.choose_one_right]
  change ( _ → _ ≤ m+1+(m + m.choose 2) * q) ∧ (_ → m+1+(m + m.choose 2) * q ≤ _)
  constructor
  · intro h
    have h' : m-1 ≤ 2*q := by omega
    nlinarith only [hb, Nat.mul_le_mul_left m h']
  · intro h
    have h' : 2*q+1 ≤ m-1 := by omega
    nlinarith only [hb, hm, Nat.mul_le_mul_left m h']

theorem max_value (d : ℕ) (hd : 2 ≤ d) :
    (Icc 2 (d+2)).sup (sizeAt d) = sizeAt d (optimum d) := by
  have hlo : 2 ≤ optimum d := by unfold optimum; omega
  have hhi : optimum d ≤ d + 2 := by unfold optimum; omega
  apply le_antisymm _ (le_sup (mem_Icc.mpr ⟨hlo, hhi⟩))
  refine Finset.sup_le_iff.mpr (fun m hm => ?_)
  obtain ⟨h1, h2⟩ := mem_Icc.mp hm
  rcases le_total m (optimum d) with h|h
  · suffices ∀ n, m ≤ n → n ≤ optimum d → sizeAt d m ≤ sizeAt d n from
      this _ h le_rfl
    intro n hn
    induction hn with
    | refl => exact fun _ => le_rfl
    | @step n hn ih =>
      intro hn'
      exact (ih (by omega)).trans ((step (h1.trans hn) (by omega)).1 hn')
  · clear hm
    induction h with
    | refl => exact le_rfl
    | @step n hn ih =>
      exact ((step (hlo.trans hn) (by omega)).2 hn).trans (ih (hlo.trans hn) (by omega))

theorem upper {d n : ℕ} (hd : 2 ≤ d) (bai : VmaxThree d)
    (hn : n ∈ coreSizes d 2) : n ≤ bound d := by
  rcases reduction hn with hs|hc
  · exact le_max_of_le_left (by simpa [Nat.mul_comm] using hs)
  · apply le_max_of_le_right
    rw [← max_value d hd]
    exact bai.2 hc

end Distinctions.TwoDeletions
