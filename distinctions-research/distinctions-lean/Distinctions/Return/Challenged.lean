module

public import Distinctions.Return.Survival
public import Distinctions.Core.FiniteProbInfo

@[expose] public section

/-!
# The conditional distribution of a challenged link

A distinguished edge of a closed circuit leaves a complementary return
walk of length m−1. The two weights form a normalized law on ordered
pairs when the transfer entries are nonnegative and the trace is positive.
No positivity of every edge or primitivity of the transfer is needed.
-/
noncomputable section
namespace Distinctions.Return
open Matrix Finset FiniteProbInfo
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (T : Matrix ι ι ℝ) (hn : ∀ i j, 0 ≤ T i j) (m : ℕ)

include hn in
theorem paths_nonneg (i j : ι) : 0 ≤ (T^m) i j := by
  induction m generalizing i j with
  | zero => rw [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih i k) (hn k j)

omit [DecidableEq ι] in
theorem trace_product (A : Matrix ι ι ℝ) :
    trace (A * T) = ∑ p : ι × ι, A p.1 p.2 * T p.2 p.1 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

def challenged (hm : 0 < m) (hp : 0 < trace (T ^ m)) : Law (ι × ι) where
  mass p := T p.1 p.2 * (T^(m-1)) p.2 p.1 / trace (T^m)
  nonneg p := div_nonneg (mul_nonneg (hn _ _) (paths_nonneg T hn _ _ _)) hp.le
  total := by
    simp only [div_eq_mul_inv,← sum_mul,← trace_product,← pow_succ',Nat.sub_add_cancel hm]
    exact mul_inv_cancel₀ hp.ne'

def marked (c : ι → ι → ℝ) : Matrix ι ι ℝ := Matrix.of (fun i j => T i j * c i j)

theorem coefficient_mean (hm : 0 < m) (hp : 0 < trace (T ^ m)) (c : ι → ι → ℝ) :
    coefficient T (marked T c) m =
      (challenged T hn m hm hp).mean (fun p => c p.1 p.2) := by
  rw [coefficient,trace_product,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  simp only [challenged,marked,of_apply]
  ring

include hn in
theorem price_range (hm : 0 < m) (hp : 0 < trace (T ^ m)) (c : ι → ι → ℝ)
    {a b : ℝ} (hc : ∀ i j, 0 < T i j → 0 < (T^(m-1)) j i → c i j ∈ Set.Icc a b) :
    coefficient T (marked T c) m ∈ Set.Icc a b := by
  let P := challenged T hn m hm hp
  have hpos (p : ι × ι) (h : 0 < P.mass p) : c p.1 p.2 ∈ Set.Icc a b := by
    change 0 < T p.1 p.2 * (T^(m-1)) p.2 p.1 / trace (T^m) at h
    have hp' := (div_pos_iff_of_pos_right hp).mp h
    exact hc _ _ (pos_of_mul_pos_left hp' (paths_nonneg T hn _ _ _))
      (pos_of_mul_pos_right hp' (hn _ _))
  rw [coefficient_mean T hn m hm hp]
  constructor
  · conv_lhs => rw [← P.mean_const a]
    refine sum_le_sum fun p _ => ?_
    rcases (P.nonneg p).eq_or_lt with hz|h
    · change P.mass p * a ≤ P.mass p * _
      rw [← hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hpos p h).1 h.le
  · conv_rhs => rw [← P.mean_const b]
    refine sum_le_sum fun p _ => ?_
    rcases (P.nonneg p).eq_or_lt with hz|h
    · change P.mass p * _ ≤ P.mass p * b
      rw [← hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hpos p h).2 h.le

end Distinctions.Return
