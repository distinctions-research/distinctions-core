module

public import Distinctions.Observer.SustainGrowth
public import Distinctions.Observer.SustainCycle

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

def imbalance (n k : ℤ) := (k:ℝ) - ↑(32*n-k : ℤ)
def size (n : ℤ) := 32*(n:ℝ)
def scale (N : ℝ) := N^2+12*N

variable {n k : ℤ}

theorem order_step (hn : 1 ≤ n) (hk : 2*n < k) (hl : k < 30*n) :
    (kernel n k).avg (fun i _ => inverseOrder (size n) (imbalance n (k+i))) ≤
      discount (size n) * inverseOrder (size n) (imbalance n k) := by
  have hs : 32 ≤ size n := by
    unfold size
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have e := variance_drift (n := (n:ℝ)) (k := (k:ℝ)) (l := ↑(32*n-k : ℤ))
    (by exact_mod_cast hn) (by exact_mod_cast hk.le)
    (by exact_mod_cast (show 2*n ≤ 32*n-k by omega)) (by push_cast; ring)
  have p : imbalance n (k+1) = imbalance n k+2 := by unfold imbalance; push_cast; ring
  have q : imbalance n (k+ -1) = imbalance n k-2 := by unfold imbalance; push_cast; ring
  rw [Law.count _ (fun i => inverseOrder (size n) (imbalance n (k+i))),p,q,add_zero]
  apply inverse_step hs e.1
  rw [show size n = (k:ℝ)+ ↑(32*n-k : ℤ) by unfold size; push_cast; ring]
  exact e.2

theorem geometric (hn : 1 ≤ n) (h : ℕ) (hk : 0 ≤ k) (hl : k ≤ 32*n) :
    late n h k ≤ scale (size n) * discount (size n)^h *
      inverseOrder (size n) (imbalance n k) := by
  have hs : 32 ≤ size n := by
    unfold size
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have a : 0 < size n := by linarith
  have b : 0 ≤ scale (size n) := by unfold scale; positivity
  have d : 0 ≤ discount (size n) := by
    rw [discount, sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  induction h generalizing k with
  | zero =>
    apply (late_le hn 0 k).trans
    rw [pow_zero,mul_one,inverseOrder,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    have lo : (0:ℝ) ≤ k := by exact_mod_cast hk
    have hi : (k:ℝ) ≤ size n := by unfold size; exact_mod_cast hl
    rw [show imbalance n k = 2*(k:ℝ)-size n by unfold imbalance size; push_cast; ring,scale]
    nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  | succ h ih =>
    rw [late]
    split
    · rename_i h₀
      obtain ⟨x,y⟩ := h₀
      have g := Law.mono (kernel_valid hn hk hl) (f := fun i _ => late n h (k+i))
        (g := fun i _ => scale (size n)*discount (size n)^h *
          inverseOrder (size n) (imbalance n (k+i)) + 0)
        (by
          intro i j lo hi _
          simp only [add_zero]
          exact ih (by omega) (by omega))
      rw [Law.affine,add_zero] at g
      refine g.trans ?_
      rw [pow_succ, ← mul_assoc, mul_assoc _ (discount _)]
      exact mul_le_mul_of_nonneg_left (order_step hn x y) (by positivity)
    · unfold inverseOrder
      positivity


/-- One run from arbitrary disorder, including the full cost of launch. -/
theorem population (hn : 1 ≤ n) (hk : 0 ≤ k) (hl : k ≤ 32*n)
    (h t : ℕ) {R : ℤ} :
    let C : ℤ := R + 4*h
    failure n C t h k C ≤
      (1 + size n/12)*discount (size n)^h + ((t:ℝ)+1)*leak n R := by
  intro C
  have hc : R + 4*(h:ℤ) ≤ C := le_rfl
  have a : 0 < size n := by
    unfold size
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  apply (renewal hn h t hc hc).trans
  apply add_le_add _ le_rfl
  apply (geometric hn h hk hl).trans
  have d : 0 ≤ discount (size n) := by
    rw [discount, sub_nonneg,div_le_iff₀ (by positivity)]
    unfold size
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [inverseOrder,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),scale]
  nlinarith [mul_nonneg a.le (sq_nonneg (imbalance n k)),sq_nonneg (imbalance n k)]

end Distinctions.Observer.Recruit
