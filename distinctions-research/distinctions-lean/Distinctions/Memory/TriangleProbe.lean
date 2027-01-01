module

public import Distinctions.Memory.Triangle
public import Distinctions.Probe.FiveSharp

@[expose] public section

/-!
# The three records in the perfect five-pattern example

*What a Memory Must Do* §21. We compute all nine limiting entries
from the reversible detector, for the positive report at setting zero.
The normalized conditional matrix is the one used by the tolerance test.
-/

noncomputable section
namespace Distinctions.Memory.Triangle
open Probe.Fair Probe.Five Probe.Quartic Real Filter Topology

def frames : Fin 3 → Frame (Label Bool) := ![base,gate false true,gate true true]

def K := kernel PR (false,true)

private def perm (x : Bool) := Equiv.addLeft (code (x,true))

private theorem translate_zero (x : Bool) : (perm x).symm 0 = code (x,true) := by
  have hd : ∀ a : ZMod 2, a + a = 0 := by decide
  have he : code (x,true) + code (x,true) = 0 := Prod.ext (funext fun _ => hd _) (hd _)
  exact ((perm x).symm_apply_eq.mpr he.symm)

private theorem from_blank (x : Bool) :
    readout K (ray base - ray (gate x true)) / 4 = 1/2 := by
  change readout K (ray base - ray (marker (perm x))) / 4 = _
  rw [base_marker_rate, translate_zero, K, kernel_code]
  norm_num [table,PR,sign]

private theorem to_blank (x : Bool) :
    readout K (ray (gate x true) - ray base) / 4 = 1/2 := by
  change readout K (ray (marker (perm x)) - ray base) / 4 = _
  rw [marker_base_rate, translate_zero, K, kernel_code]
  norm_num [table,PR,sign]

private theorem pair (x y : Bool) (h : x ≠ y) :
    readout K (ray (gate x true) - ray (gate y true)) / 4 = 1/2 := by
  apply marker_marker_rate K (perm x) (perm y)
  rw [translate_zero,translate_zero]
  exact fun he => h (congrArg Prod.fst (code_injective he))

theorem ray_rates (i j : Fin 3) :
    readout K (ray (frames i) - ray (frames j)) / 4 = if i = j then 0 else 1/2 := by
  by_cases he : i = j
  · simp [he,readout,click,mixed,energy]
  rw [if_neg he]
  fin_cases i <;> fin_cases j
  · exact (he rfl).elim
  · exact from_blank false
  · exact from_blank true
  · exact to_blank false
  · exact (he rfl).elim
  · exact pair false true (by decide)
  · exact to_blank true
  · exact pair true false (by decide)
  · exact (he rfl).elim

/-- The measurement uses a fair remote sign. Its inferred correlation
therefore subtracts four times the normalized comparison from one. -/
theorem inferred_limit {θ : ℝ} {k : ℕ → ℤ} (h : Certified PR θ k) (i j : Fin 3) :
    Tendsto (fun n => 1 - 4 * averaged (frames i) (frames j) K (phase θ k n))
      atTop (𝓝 (inferred i j)) := by
  have aux {t : ℕ → ℝ} (hn : ∀ n, sin (t n) ≠ 0)
      (hc : Tendsto (fun n => cos (t n)) atTop (𝓝 1))
      (hs : Tendsto (fun n => sin (t n)) atTop (𝓝 0)) (i j : Fin 3) :
      Tendsto (fun n => comparison (frames i) (frames j) K (t n)) atTop
        (𝓝 (if i = j then 0 else 1/2)) := by
    rw [← ray_rates]
    exact comparison_limit _ _ _ hn hc hs
  have hn (n : ℕ) : sin (phase θ k n) ≠ 0 := by
    intro he
    have hp := h.positive n
    simp [he] at hp
  have hp := aux hn h.cos_limit h.sin_limit
  have hm := aux (t := fun n => -phase θ k n) (fun n => by simpa using hn n)
    (by simpa using h.cos_limit) (by simpa using h.sin_limit.neg)
  have hd := ((((hp i j).add (hp j i)).add (hm i j)).add (hm j i)).div_const 4
  have H := (tendsto_const_nhds (x := (1:ℝ))).sub (hd.const_mul 4)
  by_cases hij : i = j
  · norm_num [inferred,adjusted,hij,averaged] at H ⊢
    exact H
  · norm_num [inferred,adjusted,hij,Ne.symm hij,averaged] at H ⊢
    exact H

end Distinctions.Memory.Triangle
