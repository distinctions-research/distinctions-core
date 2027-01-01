module

public import Distinctions.Observer.SustainTariff

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

def weakSupply (N k : ℤ) := law (1/10) k (N-k : ℤ)
def stored (N k z : ℤ) : ℝ :=
  target (1/10) N * (z+4:ℝ) + price (1/10) N * (2*(k:ℝ)-N)^2

/-- Expected number of attempts up to and including the first unpaid attempt,
truncated at h. The account can keep all profits without a cap. -/
def life (N : ℤ) : ℕ → ℤ → ℤ → ℝ
  | 0, _, _ => 0
  | h+1, k, z => if 0 ≤ k ∧ k ≤ N ∧ 0 ≤ z then
      1 + (weakSupply N k).avg (fun i j => life N h (k+i) (z+j)) else 0

variable {N k z : ℤ}

theorem accounting (N k z : ℤ) (w : Law) :
    w.avg (fun i j => stored N (k+i) (z+j)) =
      stored N k z + target (1/10) N * (3*w.net-1) +
        price (1/10) N * gain w ((k:ℝ)- ↑(N-k : ℤ)) := by
  unfold avg stored idle net sale buy gain up down
  push_cast
  ring

theorem prices (h : 128 ≤ N) :
    0 < target (1/10) N ∧ 0 ≤ price (1/10) N ∧
    price (1/10) N * (N:ℝ)^2 ≤ 3/2 * N * target (1/10) N := by
  have n : (128:ℝ) ≤ N := by exact_mod_cast h
  unfold target price
  refine ⟨by nlinarith, by linarith, by nlinarith⟩

theorem truncation (h : 128 ≤ N) (t : ℕ) (hz : -4 ≤ z) (k : ℤ) :
    target (1/10) N * life N t k z ≤ 16 * stored N k z := by
  obtain ⟨a,b,_⟩ := prices h
  have pos (x y : ℤ) (u : -4 ≤ y) : 0 ≤ stored N x y := by
    have r : (0:ℝ) ≤ y+4 := by linarith [show (-4:ℝ) ≤ y by exact_mod_cast u]
    unfold stored
    positivity
  induction t generalizing k z with
  | zero =>
    rw [life,mul_zero]
    exact mul_nonneg (by norm_num) (pos k z hz)
  | succ t ih =>
    rw [life]
    split
    · rename_i h₁
      obtain ⟨lo,hi,z₀⟩ := h₁
      have hw : (weakSupply N k).valid :=
        stochastic lo (by omega) (by omega) (by norm_num) (by norm_num)
      have m := Law.mono hw (f := fun i j => target (1/10) N * life N t (k+i) (z+j) + 0)
        (g := fun i j => 16 * stored N (k+i) (z+j) + 0)
        (by
          intro i j _ _ hj
          simp only [add_zero]
          exact ih (by omega) (k+i))
      rw [Law.affine, Law.affine, accounting] at m
      have y : (k:ℝ) + ↑(N-k : ℤ) = N := by push_cast; ring
      have d := deficit (k := (k:ℝ)) (l := ↑(N-k : ℤ)) (by rw [y]; exact_mod_cast h) hw
      dsimp only at d
      rw [y] at d
      unfold weakSupply at *
      linarith only [m,d]
    · rw [mul_zero]
      exact mul_nonneg (by norm_num) (pos k z hz)


/-- No initial orientation can buy more than a linear expected lifetime
at the second supply quality, even with unlimited space to bank profits. -/
theorem insolvency (h : 128 ≤ N) (t : ℕ) (hk : 0 ≤ k) (hl : k ≤ N) (hz : 0 ≤ z) :
    life N t k z ≤ 16*((z:ℝ)+4) + 24*N := by
  have x : (0:ℝ) ≤ k := by exact_mod_cast hk
  have y : (k:ℝ) ≤ N := by exact_mod_cast hl
  obtain ⟨a,b,c⟩ := prices h
  have p : (2*(k:ℝ)-N)^2 ≤ (N:ℝ)^2 := by nlinarith [mul_nonneg x (sub_nonneg.mpr y)]
  apply le_of_mul_le_mul_left _ a
  have m := truncation h t (by omega : -4 ≤ z) k
  unfold stored at m
  linarith only [m,c,mul_le_mul_of_nonneg_left p b]

theorem initial_surplus {k : ℝ} (h : 2 < k) :
    3*(law (1/10) k 0).net - 1 = 1/20 := by
  rw [current _ (by linarith : 2 < k+0)]
  norm_num [agree]

end Distinctions.Observer.Recruit
