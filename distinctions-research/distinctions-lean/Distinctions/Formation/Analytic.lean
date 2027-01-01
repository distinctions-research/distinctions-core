module

public import Distinctions.Formation.Rate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Real guarantees for the rational exponential and logarithm certificates

The finite sums used by the kernel are the partial sums of the real series.
For the logarithm the omitted odd terms are bounded by a geometric series
with the first omitted denominator retained.
-/

noncomputable section
namespace Distinctions.Formation.Rate
open Finset Real

private theorem cast_sum (n : ℕ) (f : ℕ → ℚ) :
    (((List.range n).map f).sum : ℚ) = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext i
  simp

theorem exp_enclosure {q : ℚ} (h : 0 ≤ q) (h' : q ≤ 2) :
    (expLo q : ℝ) ≤ exp q ∧ exp q ≤ (expHi q : ℝ) := by
  have hx : 0 ≤ (q : ℝ) := by exact_mod_cast h
  have hx' : (q : ℝ) ≤ 2 := by exact_mod_cast h'
  have e : (expLo q : ℝ) = ∑ k ∈ range 20, (q : ℝ) ^ k / k.factorial := by
    rw [expLo, cast_sum, Rat.cast_sum]
    simp
  refine ⟨e.trans_le (sum_le_exp_of_nonneg hx _), ?_⟩
  have err : |exp (q : ℝ) - ∑ k ∈ range 20, (q : ℝ) ^ k / k.factorial| ≤
      |(q : ℝ)| ^ 20 / (Nat.factorial 20 : ℝ) * 2 := by
    have hc : ‖((q : ℝ) : ℂ)‖ / (↑(Nat.succ 20) : ℝ) ≤ 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      norm_num
      linarith
    have aux := Complex.exp_bound' hc
    rw [Complex.norm_real, Real.norm_eq_abs] at aux
    convert aux using 2
    norm_cast
  rw [abs_of_nonneg hx] at err
  rw [expHi, Rat.cast_add, e]
  push_cast
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) err)).trans_eq (by ring)

def logTerm (y : ℝ) (k : ℕ) :=
  2 * (1 / (2 * (k : ℝ) + 1)) * y ^ (2 * k + 1)

theorem log_tail {x : ℝ} (h : 1 ≤ x) (n : ℕ) :
    let y := (x - 1) / (x + 1)
    let s := ∑ k ∈ range n, logTerm y k
    s ≤ log x ∧ log x ≤ s + 2 * y ^ (2*n + 1) / ((2*(n:ℝ)+1)*(1-y^2)) := by
  intro y s
  have hy : 0 ≤ y := div_nonneg (by linarith) (by linarith)
  have ht : y < 1 := (div_lt_one (by linarith : 0 < x+1)).2 (by linarith)
  have hs : HasSum (logTerm y) (log x) := by
    have hu := Real.hasSum_log_one_add (sub_nonneg.mpr h)
    rw [show x - 1 + 2 = x + 1 by ring, show 1 + (x - 1) = x by ring] at hu
    exact hu
  have tail : HasSum (fun i => logTerm y (i+n)) (log x - s) := (hasSum_nat_add_iff' n).mpr hs
  refine ⟨sub_nonneg.mp (tail.nonneg (fun _ => by unfold logTerm; positivity)), ?_⟩
  have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg y)
    (by nlinarith : y^2 < 1)).mul_left (2 * y ^ (2*n+1) / (2*(n:ℝ)+1))
  rw [← sub_le_iff_le_add']
  refine (hasSum_le (fun i => ?_) tail hgeo).trans_eq (by rw [div_mul_eq_div_div, div_eq_mul_inv _ (1-y^2)])
  dsimp only [logTerm]
  rw [show 2*(i+n)+1 = (2*n+1) + 2*i by omega, pow_add, pow_mul]
  push_cast
  calc
    _ ≤ 2 * (1 / (2 * (n:ℝ) + 1)) * (y ^ (2*n+1) * (y^2)^i) := by
      gcongr
      linarith [(Nat.cast_nonneg (α := ℝ) i)]
    _ = _ := by ring

theorem log_enclosure {q : ℚ} (h : 1 ≤ q) :
    (logLo q : ℝ) ≤ log q ∧ log q ≤ (logHi q : ℝ) := by
  have hx : 1 ≤ (q : ℝ) := by exact_mod_cast h
  have e : (logLo q : ℝ) = ∑ k ∈ range 10, logTerm (((q:ℝ)-1)/(q+1)) k := by
    rw [logLo, Rat.cast_mul, cast_sum, Rat.cast_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    unfold logTerm
    push_cast
    ring
  rw [logHi, Rat.cast_add, e]
  push_cast
  simpa only [Nat.cast_ofNat, show (2:ℝ)*10 + 1 = 21 by norm_num] using log_tail hx 10

end Distinctions.Formation.Rate
