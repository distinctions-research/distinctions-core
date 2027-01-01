module

public import Distinctions.Observer.SustainStart
public import Distinctions.Observer.SustainService

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

/-- Successive attempts use the same kernel and cap throughout.
At first entry we count the sign that reached 30n. Neither the change
of coordinates nor the stopping test is a control on the dynamics. -/
def failure (n cap : ℤ) (t : ℕ) : ℕ → ℤ → ℤ → ℝ
  | 0, k, z => if inside n k then 1 else ruin n cap t (max k (32*n-k)) z
  | h+1, k, z => if inside n k then
      (kernel n k).avg (fun i j => failure n cap t h (k+i) (min cap (z+j)))
    else ruin n cap t (max k (32*n-k)) z

/-- Reversing which sign is counted preserves every cash increment. -/
theorem rename_sign (e k l : ℝ) (g : ℤ → ℤ → ℝ) :
    (law e k l).avg g = (law e l k).avg (fun i j => g (-i) j) := by
  simp only [avg, idle, sale, buy, law, neg_neg, neg_zero]
  ring

variable {n k z R cap : ℤ}

theorem renewal (hn : 1 ≤ n) (h t : ℕ)
    (hc : R + 4*h ≤ cap) (hz : R + 4*h ≤ z) :
    failure n cap t h k z ≤ late n h k + ((t:ℝ)+1)*leak n R := by
  have outside (k z : ℤ) (a : ¬ inside n k) (b : R ≤ z) :
      ruin n cap t (max k (32*n-k)) z ≤ ((t:ℝ)+1)*leak n R := by
    unfold inside at a
    exact service hn t (by omega) b (by omega)
  induction h generalizing k z with
  | zero =>
    rw [failure, late]
    split
    · have p : 0 ≤ leak n R :=
        add_nonneg (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _)
      exact le_add_of_nonneg_right (by positivity)
    · rename_i a
      rw [zero_add]
      exact outside k z a (by omega)
  | succ h ih =>
    rw [failure, late]
    split
    · rename_i a
      obtain ⟨a,b⟩ := a
      have m := Law.mono (kernel_valid hn (by omega : 0 ≤ k) (by omega))
        (f := fun i j => failure n cap t h (k+i) (min cap (z+j)))
        (g := fun i _ => 1 * late n h (k+i) + ((t:ℝ)+1)*leak n R)
        (by
          intro i j _ _ lo
          simp only [one_mul]
          exact ih (by omega) (by omega))
      rw [Law.affine,one_mul] at m
      exact m
    · rename_i a
      rw [zero_add]
      exact outside k z a (by omega)


end Distinctions.Observer.Recruit
