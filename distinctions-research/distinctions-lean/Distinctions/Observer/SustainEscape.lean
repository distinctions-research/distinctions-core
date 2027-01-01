module

public import Distinctions.Observer.SustainKernel

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

variable {n k l : ℝ}

/-- The gain from the random walk term is still present at exact balance. -/
theorem escape (hn : 1 ≤ n) (hk : 2*n ≤ k) (hl : 2*n ≤ l) (hs : k+l = 32*n) :
    let w := law (1/64) k l
    (1:ℝ)/10 ≤ 4*(k-l)*(w.up-w.down) + 4*(w.up+w.down) := by
  have h : 2 < k+l := by linarith
  have h₀ : 0 < k+l := by linarith
  have h₁ : 0 < k+l-1 := by linarith
  have h₂ : 0 < k+l-2 := by linarith
  have h₃ : 60*n^2 ≤ k*l := by
    have a := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)
    rw [show k = 32*n-l by linarith] at a ⊢
    nlinarith
  have p : 1/64 ≤ k*l / ((k+l-1)*(k+l-2)) := by
    rw [le_div_iff₀ (mul_pos h₁ h₂),hs]
    nlinarith
  have t : 0 ≤ 4*(k-l)*((law (1/64) k l).up - (law (1/64) k l).down) := by
    rw [show (4:ℝ)*(k-l) = 2*(k-l)*2 by ring, mul_assoc, drift _ h]
    rw [← mul_assoc, ← mul_div_assoc]
    apply mul_nonneg _ (sub_nonneg.mpr p)
    exact div_nonneg (by nlinarith [sq_nonneg (k-l)]) h₀.le
  have u : 1/18 ≤ mixed k l + mixed l k := by
    rw [(triple_split h).1, agree, sub_sub_cancel]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), le_div_iff₀ (mul_pos h₀ h₁), hs]
    nlinarith
  have g : 0 ≤ same k l + same l k := by
    have x : 0 ≤ k*(k-1)*(k-2) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have y : 0 ≤ l*(l-1)*(l-2) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    unfold same total
    rw [add_comm l k]
    positivity
  dsimp only
  have r : 1/10 ≤ 4*((law (1/64) k l).up + (law (1/64) k l).down) := by
    simp only [up,down,law]
    linarith only [u,g]
  linarith only [t,r]

end Distinctions.Observer.Recruit
