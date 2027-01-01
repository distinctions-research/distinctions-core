module

public import Distinctions.Observer.SustainBand

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

def signRisk (n k : ℤ) : ℝ := 2 ^ (28*n-k)
def cashRisk (z : ℤ) : ℝ := (21/20 : ℝ) ^ (-z)
def leak (n cap : ℤ) := signRisk n (30*n) + cashRisk cap

variable {n k : ℤ}

theorem buffer (hn : 1 ≤ n) (hk : 28*n ≤ k) (ht : k ≤ 32*n) :
    (kernel n k).avg (fun i _ => signRisk n (k+i)) ≤ signRisk n k + signRisk n (30*n) := by
  by_cases h : k ≤ 30*n
  · have t : 2 * (kernel n k).down ≤ (kernel n k).up :=
      inward (n := (n:ℝ)) (by exact_mod_cast hn) (by exact_mod_cast hk)
        (by exact_mod_cast h) (by push_cast; ring)
    have a : signRisk n (k+1) = signRisk n k * (2:ℝ)⁻¹ := by
      unfold signRisk
      rw [show 28*n-(k+1) = 28*n-k + (-1) by omega, zpow_add₀ (by norm_num), zpow_neg_one]
    have b : signRisk n (k+ -1) = signRisk n k * 2 := by
      unfold signRisk
      rw [show 28*n-(k+ -1) = 28*n-k + 1 by omega, zpow_add₀ (by norm_num), zpow_one]
    rw [Law.count _ (fun i => signRisk n (k+i)), a, b, add_zero]
    have p : 0 ≤ signRisk n k := zpow_nonneg (by norm_num) _
    have d : 0 ≤ signRisk n (30*n) := zpow_nonneg (by norm_num) _
    linarith only [mul_le_mul_of_nonneg_left t p,d]
  · have m := Law.mono (kernel_valid hn (by omega : 0 ≤ k) ht)
      (f := fun i _ => signRisk n (k+i)) (g := fun _ _ => signRisk n (30*n))
      (fun _ _ _ _ _ => zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
    rw [Law.flat] at m
    exact m.trans (le_add_of_nonneg_left (zpow_nonneg (by norm_num) _))

theorem revenue (hn : 1 ≤ n) (hk : 28*n ≤ k) (ht : k ≤ 32*n) (z : ℤ) :
    (kernel n k).avg (fun _ j => cashRisk (z+j)) ≤ cashRisk z := by
  have e : 3/8 ≤ (kernel n k).sale ∧ (kernel n k).buy ≤ 1/64 :=
    earnings (n := (n:ℝ)) (by exact_mod_cast hn) (by exact_mod_cast hk)
      (by exact_mod_cast (show 0 ≤ 32*n-k by omega)) (by push_cast; ring)
  have h (j : ℤ) : cashRisk (z+j) = cashRisk z * cashRisk j := by
    unfold cashRisk
    rw [neg_add, zpow_add₀ (by norm_num)]
  rw [Law.money _ (fun j => cashRisk (z+j)),h,h,h]
  have a : 0 ≤ cashRisk z := zpow_nonneg (by norm_num) _
  have u : cashRisk 2 = (20/21:ℝ)^2 := by norm_num [cashRisk]
  have v : cashRisk (-4) = (21/20:ℝ)^4 := by norm_num [cashRisk]
  have w : cashRisk (-1) = 21/20 := by norm_num [cashRisk]
  rw [u,v,w]
  linarith only [a,mul_le_mul_of_nonneg_left e.1 a,mul_le_mul_of_nonneg_left e.2 a]

theorem clipped (hn : 1 ≤ n) (hk : 28*n ≤ k) (ht : k ≤ 32*n) (z cap : ℤ) :
    (kernel n k).avg (fun _ j => cashRisk (min cap (z+j))) ≤ cashRisk z + cashRisk cap := by
  have t := Law.mono (kernel_valid hn (by omega : 0 ≤ k) ht)
    (f := fun _ j => cashRisk (min cap (z+j))) (g := fun _ j => 1 * cashRisk (z+j) + cashRisk cap)
    (by
      intro i j _ _ _
      simp only [one_mul]
      rcases le_total cap (z+j) with a|a
      · rw [min_eq_left a]
        exact le_add_of_nonneg_left (zpow_nonneg (by norm_num) _)
      · rw [min_eq_right a]
        exact le_add_of_nonneg_right (zpow_nonneg (by norm_num) _))
  rw [Law.affine, one_mul] at t
  exact t.trans (add_le_add (revenue hn hk ht z) le_rfl)

end Distinctions.Observer.Recruit
