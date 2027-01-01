module

public import Distinctions.Observer.SustainCapital

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

/-- Crossing either boundary during t attempts, including the state at entry.
A count above N has zero incoming mass. -/
def ruin (n cap : ℤ) : ℕ → ℤ → ℤ → ℝ
  | 0, k, z => if k < 28*n ∨ z < 0 then 1 else 0
  | t+1, k, z => if k < 28*n ∨ z < 0 then 1 else
      if 32*n < k then 0 else
      (kernel n k).avg (fun i j => ruin n cap t (k+i) (min cap (z+j)))

theorem no_overflow (n : ℤ) :
    (kernel n (32*n)).fu = 0 ∧ (kernel n (32*n)).bu = 0 := by
  simp [kernel,law,mixed,same]

theorem dual (n k z cap : ℤ) (t : ℕ) :
    0 ≤ signRisk n k + cashRisk z + (t:ℝ) * leak n cap ∧
    (k < 28*n ∨ z < 0 → 1 ≤ signRisk n k + cashRisk z + (t:ℝ) * leak n cap) := by
  have s : 0 ≤ signRisk n k := zpow_nonneg (by norm_num) _
  have b : 0 ≤ cashRisk z := zpow_nonneg (by norm_num) _
  have u : 0 ≤ leak n cap :=
    add_nonneg (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _)
  have x := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) u
  refine ⟨by linarith, ?_⟩
  rintro (h|h)
  · have g : 1 ≤ signRisk n k := one_le_zpow₀ (by norm_num) (by omega)
    linarith
  · have g : 1 ≤ cashRisk z := one_le_zpow₀ (by norm_num) (by omega)
    linarith


theorem protected_run {n : ℤ} (hn : 1 ≤ n) (cap : ℤ) (t : ℕ) (k z : ℤ) :
    ruin n cap t k z ≤ signRisk n k + cashRisk z + (t:ℝ) * leak n cap := by
  induction t generalizing k z with
  | zero =>
    rw [ruin]; split
    · exact (dual _ _ _ _ _).2 (by assumption)
    · exact (dual _ _ _ _ _).1
  | succ t ih =>
    rw [ruin]; split
    · exact (dual _ _ _ _ _).2 (by assumption)
    rename_i a
    split
    · exact (dual _ _ _ _ _).1
    rename_i b
    have hk : 28*n ≤ k := by omega
    have ht : k ≤ 32*n := by omega
    refine (Law.mono (kernel_valid hn (by omega : 0 ≤ k) ht)
      (g := fun i j => signRisk n (k+i) + cashRisk (min cap (z+j)) + (t:ℝ)*leak n cap)
      (fun i j _ _ _ => ih (k+i) (min cap (z+j)))).trans ?_
    rw [Law.linear _ (fun i _ => signRisk n (k+i)) (fun _ j => cashRisk (min cap (z+j))),
      Nat.cast_succ,leak]
    linarith only [buffer hn hk ht,clipped hn hk ht z cap]

theorem service {n k z cap R : ℤ} (hn : 1 ≤ n) (t : ℕ) (hk : 30*n ≤ k)
    (hz : R ≤ z) (hc : R ≤ cap) :
    ruin n cap t k z ≤ ((t:ℝ)+1) * leak n R := by
  apply (protected_run hn cap t k z).trans
  have a : signRisk n k ≤ signRisk n (30*n) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have b : cashRisk z ≤ cashRisk R := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have c : cashRisk cap ≤ cashRisk R := zpow_le_zpow_right₀ (by norm_num) (by omega)
  unfold leak
  linarith only [a,b,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) t)]

end Distinctions.Observer.Recruit
