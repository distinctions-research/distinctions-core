module

public import Distinctions.Observer.SustainEscape

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

/-- Missing squared order, measured in units of the least one-step gain. -/
def waitCost (n k : ℤ) : ℝ := 40 * (k:ℝ) * (32 * n - k)

variable {n k : ℤ}

theorem countdown (hn : 1 ≤ n) (hk : 2*n < k) (hl : k < 30*n) :
    (kernel n k).avg (fun i _ => waitCost n (k+i)) + 1 ≤ waitCost n k := by
  have e := escape (n := (n:ℝ)) (k := (k:ℝ)) (l := ↑(32*n-k : ℤ))
    (by exact_mod_cast hn) (by exact_mod_cast hk.le)
    (by exact_mod_cast (show 2*n ≤ 32*n-k by omega)) (by push_cast; ring)
  change (1:ℝ)/10 ≤ 4*((k:ℝ)- ↑(32*n-k : ℤ)) * ((kernel n k).up-(kernel n k).down)
    + 4*((kernel n k).up+(kernel n k).down) at e
  rw [Law.count _ (fun i => waitCost n (k+i))]
  unfold waitCost
  push_cast at *
  linarith only [e]

def inside (n k : ℤ) := 2*n < k ∧ k < 30*n
instance (n k : ℤ) : Decidable (inside n k) := by unfold inside; infer_instance

/-- Survive t attempts strictly between the two starting thresholds. -/
def late (n : ℤ) : ℕ → ℤ → ℝ
  | 0, k => if inside n k then 1 else 0
  | t+1, k => if inside n k then (kernel n k).avg (fun i _ => late n t (k+i)) else 0

theorem late_le (hn : 1 ≤ n) (t : ℕ) (k : ℤ) : late n t k ≤ 1 := by
  induction t generalizing k with
  | zero => rw [late]; split <;> norm_num
  | succ t ih =>
    rw [late]
    split
    · next a =>
        obtain ⟨a,b⟩ := a
        exact (Law.mono (kernel_valid hn (by omega : 0 ≤ k) (by omega))
          (g := fun _ _ => 1) (fun i _ _ _ _ => ih (k+i))).trans_eq (Law.flat _ _)
    · norm_num

theorem launch (hn : 1 ≤ n) (t : ℕ) (hk : 0 ≤ k) (hl : k ≤ 32*n) :
    (t:ℝ) * late n t k ≤ waitCost n k := by
  induction t generalizing k with
  | zero =>
    have a : (0:ℝ) ≤ 32*n-k := sub_nonneg.mpr (by exact_mod_cast hl)
    rw [Nat.cast_zero, zero_mul, waitCost]
    positivity
  | succ t ih =>
    rw [late]
    split
    · next a =>
        obtain ⟨a,b⟩ := a
        have m := Law.mono (kernel_valid hn hk hl) (f := fun i _ => (t:ℝ)*late n t (k+i)+0)
          (g := fun i _ => waitCost n (k+i)) (by
            intro i j lo hi _
            simp only [add_zero]
            exact ih (by omega) (by omega))
        rw [Law.affine] at m
        have p := late_le hn (t+1) k
        rw [late, if_pos ⟨a,b⟩] at p
        rw [Nat.cast_succ]
        linarith only [p,m,countdown hn a b]
    · have a : (0:ℝ) ≤ 32*n-k := sub_nonneg.mpr (by exact_mod_cast hl)
      rw [mul_zero, waitCost]
      positivity

theorem startup (hn : 1 ≤ n) (t : ℕ) (hk : 0 ≤ k) (hl : k ≤ 32*n) :
    (t:ℝ) * late n t k ≤ 10*(32*(n:ℝ))^2 := by
  apply (launch hn t hk hl).trans
  unfold waitCost
  nlinarith [sq_nonneg ((k:ℝ)-16*n)]

end Distinctions.Observer.Recruit
