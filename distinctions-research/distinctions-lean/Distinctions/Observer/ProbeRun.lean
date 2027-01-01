module

public import Distinctions.Observer.ProbePotential
public import Distinctions.Observer.ProbePath

@[expose] public section

/-!
# The cost of repeated sampling on a fixed path

Slots start at one. Set the unused bit at zero equal to the first
bit when counting switches. A full block draws one uniform location
conditional on everything that set its length. A last partial block
draws from the same full set, paying only for the slots actually used.
The cost of a probe is half an expected mistake.
-/

noncomputable section
namespace Distinctions.Observer.ProbeScale

open Finset Real

def tailCost (b : ℕ → Bool) (r t n i : ℕ) : ℝ :=
  ∑ k ∈ range n, if k = i then (1:ℝ)/2
    else if (if k < i then b r else b (t+i)) = b (t+k) then 0 else 1

theorem tail_bound (b : ℕ → Bool) (r t n i : ℕ) :
    tailCost b r t n i ≤ n := by
  unfold tailCost
  calc
    _ ≤ ∑ _k ∈ range n, (1 : ℝ) := by
      apply sum_le_sum
      intro k _
      split_ifs <;> norm_num
    _ = _ := by simp

/-- Average over the planned locations before advancing the clock.
The last branch handles both a truncated block and an empty tail. -/
def remaining (b : ℕ → Bool) (m r t j : ℕ) : ℝ :=
  if _h : t + width t j ≤ m+1 then
    (∑ i : Fin (width t j), ((errors (slots b r t j) i : ℝ) + 1/2 +
      remaining b m (t+i.val) (t+width t j) (j+mark (slots b r t j) i))) / width t j
  else
    (∑ i : Fin (width t j), tailCost b r t (m+1-t) i.val) / width t j
termination_by m+1-t
decreasing_by have := ProbeScale.floor t j; omega

theorem remaining_bound (b : ℕ → Bool) (m K : ℕ) (hk : changes b m ≤ K)
    (r t j : ℕ) (hr : r < t) (ht : t ≤ m+1) (hj : j ≤ changes b r) :
    remaining b m r t j ≤ reserve m K t j := by
  have hjk := hj.trans ((changes_mono b (show r ≤ m by omega)).trans hk)
  have low := ProbeScale.floor t j
  have pos : 0 < (width t j : ℝ) := by exact_mod_cast (show 0 < width t j by omega)
  rw [remaining]
  split
  · rename_i full
    let s := slots b r t j
    have step (i : Fin (width t j)) :
        1 + 2*(width t j : ℝ)*(mark s i : ℝ) +
          remaining b m (t+i.val) (t+width t j) (j+mark s i) ≤ reserve m K t j := by
      apply le_trans _ (reserve_step (h := mark s i) (by omega : t ≤ m) hjk
        (by unfold mark; split <;> decide))
      apply add_le_add le_rfl
      exact remaining_bound b m K hk _ _ _ (by omega) full (update b hr hj i)
    have hs := sum_le_sum (s := univ) fun i _ => step i
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← Nat.cast_sum,marked,
        sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hs
    have hu : ∑ i, (errors s i : ℝ) ≤ 2 * (width t j : ℝ) * s.card := by
      exact_mod_cast uniform s
    apply (div_le_iff₀ pos).mpr
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [s] at hs hu
    linarith only [pos,hs,hu]
  · rename_i last
    have cap : ((m+1-t : ℕ):ℝ) ≤ max 4 (√(m:ℝ)) := by
      by_cases h : t ≤ m
      · exact partial_count (j := j) h (by omega)
      · rw [show m+1-t = 0 by omega,Nat.cast_zero]
        exact le_max_of_le_left (by norm_num)
    refine le_trans ?_ (cap.trans (reserve_end ht hjk))
    apply (div_le_iff₀ pos).mpr
    apply (sum_le_sum (s := univ) (fun i : Fin (width t j) => fun _ => tail_bound b r t (m+1-t) i.val)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
termination_by m+1-t
decreasing_by omega

/-- First probe at slot one, ordinary repairs at two and three. -/
def run (b : ℕ → Bool) (m : ℕ) : ℝ :=
  tailCost b 1 1 (min 3 m) 0 + remaining b m 1 4 0

theorem run_bound (b : ℕ → Bool) (m K : ℕ) (hm : 3 ≤ m) (hk : changes b m ≤ K) :
    run b m ≤ 3 + 5*√((m:ℝ)*((K:ℝ)+1)) + 8*K +
      4*√(m:ℝ)*√(K:ℝ) + max 4 (√(m:ℝ)) := by
  have initial := tail_bound b 1 1 (min 3 m) 0
  rw [min_eq_left hm] at initial
  have tail := remaining_bound b m K hk 1 4 0 (by decide) (by omega) (Nat.zero_le _)
  have smaller : reserve m K 4 0 ≤ reserve m K 1 0 := by
    unfold reserve
    have h := Real.sqrt_le_sqrt (show ((1:ℕ):ℝ) ≤ ((4:ℕ):ℝ) by norm_num)
    have g := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 5 * √((K:ℝ)+1) by positivity)
    linarith only [g]
  unfold run
  rw [min_eq_left hm]
  push_cast at initial
  linarith only [initial,tail,smaller,reserve_total m K]

/-- An absolute constant for the whole range of nonzero switch budgets.
The sampler does not take K as an input. -/
theorem run_rate (b : ℕ → Bool) (m K : ℕ) (hp : 1 ≤ K) (hm : K < m)
    (hk : changes b m ≤ K) :
    run b m ≤ 29 * √((m:ℝ) * K) := by
  have h1 : (1:ℝ) ≤ K := by exact_mod_cast hp
  have h2 : (K:ℝ) ≤ m := by exact_mod_cast hm.le
  have hh : (K:ℝ) ≤ √((m:ℝ)*K) := Real.le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
  have one := h1.trans hh
  by_cases big : 3 ≤ m
  · have ha : √((m:ℝ)*((K:ℝ)+1)) ≤ 2*√((m:ℝ)*K) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)]
    have hb : max 4 (√(m:ℝ)) ≤ 4*√((m:ℝ)*K) := by
      have hc := Real.sqrt_le_sqrt (show (m:ℝ) ≤ (m:ℝ)*K by
        simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m))
      exact max_le (by linarith) (by linarith)
    have h := run_bound b m K big hk
    rw [mul_assoc 4,← Real.sqrt_mul (Nat.cast_nonneg _)] at h
    linarith only [h,one,hh,ha,hb]
  · have h0 : remaining b m 1 4 0 = 0 := by
      rw [remaining,dif_neg (by omega)]
      simp [show m+1-4 = 0 by omega,tailCost]
    unfold run
    rw [h0,add_zero]
    exact (tail_bound _ _ _ _ _).trans (by
      have : ((min 3 m : ℕ):ℝ) ≤ 3 := by exact_mod_cast min_le_left 3 m
      linarith)

end Distinctions.Observer.ProbeScale
