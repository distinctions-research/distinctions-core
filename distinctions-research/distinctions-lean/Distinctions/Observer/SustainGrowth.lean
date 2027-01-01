module

public import Distinctions.Observer.SustainEscape

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

/-! The finite startup tail. Compare second moment and drift BEFORE
taking an inverse. The bound holds at the symmetric configuration. -/

theorem variance_drift {n k l : ℝ} (hn : 1 ≤ n) (hk : 2*n ≤ k) (hl : 2*n ≤ l)
    (hs : k+l = 32*n) :
    let w := law (1/64) k l
    1/40 ≤ w.up+w.down ∧
    (k-l)^2*(w.up+w.down) ≤ 3*(k+l)*((k-l)*(w.up-w.down)) := by
  let w := law (1/64) k l
  let X := k*l/((k+l-1)*(k+l-2))
  let Y := k*l/((k+l)*(k+l-1))
  have h : 2 < k+l := by linarith
  have h₀ : 0 < k+l := by linarith
  have h₁ : 0 < k+l-1 := by linarith
  have h₂ : 0 < k+l-2 := by linarith
  have h₃ : 60*n^2 ≤ k*l := by
    have a := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)
    rw [show k = 32*n-l by linarith] at a ⊢
    nlinarith
  have u : 1/18 ≤ Y := by
    unfold Y
    rw [le_div_iff₀ (mul_pos h₀ h₁), hs]
    nlinarith
  have v : Y ≤ X := div_le_div_of_nonneg_left (by nlinarith)
    (mul_pos h₁ h₂) (by nlinarith)
  have s : w.up+w.down = 1/128 + 60/128*Y := by
    obtain ⟨a,b⟩ := triple_split h
    have q : agree k l = 1-2*Y := by unfold agree Y; ring
    simp only [w,up,down,law]
    linarith only [a,b,q]
  have r : 3*(k+l)*((k-l)*(w.up-w.down)) = (k-l)^2*(3/2*(X-1/64)) := by
    have d : 2*(w.up-w.down) = (k-l)/(k+l)*(X-1/64) := drift _ h
    conv_lhs => rw [show (3:ℝ)*(k+l)*((k-l)*(w.up-w.down)) =
      3/2*(k+l)*(k-l)*(2*(w.up-w.down)) by ring,d]
    field_simp
    ring
  change 1/40 ≤ w.up+w.down ∧ _
  refine ⟨by linarith only [s,u], ?_⟩
  apply le_trans _ r.ge
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change w.up+w.down ≤ _
  linarith only [s,u,v]


theorem numerator {N M s a : ℝ} (h : 32 ≤ N) (hs : 1/40 ≤ s) (ha : M^2*s ≤ 3*N*a) :
    ((M+2)^2+12*N)*((M-2)^2+12*N) ≤
      1280*N*(s*(12*N+4-3*M^2)+a*(12*N+M^2)) := by
  have h₁ : 0 ≤ 12*N+M^2 := by nlinarith
  have h₂ : 0 ≤ 12*N^2+4*N+N*M^2+M^4/3 := by
    have t : 0 ≤ N := by linarith
    positivity
  have h₃ := mul_le_mul_of_nonneg_right ha h₁
  have h₄ := mul_le_mul_of_nonneg_right hs h₂
  have p : 0 ≤ N*M^2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith only [h₃,h₄,p,sq_nonneg M,sq_nonneg (M^2),sq_nonneg N,h]

def inverseOrder (N M : ℝ) := 1 / (M^2+12*N)
def discount (N : ℝ) := 1 - 1/(320*N)

theorem inverse_step {N M u d : ℝ} (h : 32 ≤ N) (hs : 1/40 ≤ u+d)
    (ha : M^2*(u+d) ≤ 3*N*(M*(u-d))) :
    u*inverseOrder N (M+2) + d*inverseOrder N (M-2) + (1-u-d)*inverseOrder N M ≤
      discount N * inverseOrder N M := by
  have h₀ : 0 < N := by linarith
  have p : 0 < (M+2)^2+12*N := by positivity
  have q : 0 < (M-2)^2+12*N := by positivity
  have r : 0 < M^2+12*N := by positivity
  have t := numerator h hs ha
  unfold inverseOrder discount
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right t r.le]

end Distinctions.Observer.Recruit
