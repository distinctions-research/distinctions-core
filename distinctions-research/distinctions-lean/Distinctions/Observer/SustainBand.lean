module

public import Distinctions.Observer.SustainKernel

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

variable {k l n : ℝ}

theorem earnings (hn : 1 ≤ n) (hk : 28*n ≤ k) (hl : 0 ≤ l) (hs : k+l = 32*n) :
    3/8 ≤ (law (1/64) k l).sale ∧ (law (1/64) k l).buy ≤ 1/64 := by
  have h : 2 < k+l := by linarith
  have h₁ : 0 < k+l-1 := by linarith
  have h₀ : 0 < k+l := by linarith
  have h₂ : 0 ≤ k := by linarith
  have bnd : k*l ≤ 112*n^2 := by
    have m : 0 ≤ (4*n-l)*(28*n-l) := mul_nonneg (by linarith) (by linarith)
    rw [show k = 32*n-l by linarith]
    nlinarith
  have low : 16/21 ≤ agree k l := by
    unfold agree
    rw [le_sub_comm, div_le_iff₀ (mul_pos h₀ h₁), hs]
    nlinarith
  have high : agree k l ≤ 1 :=
    sub_le_self _ (div_nonneg (by positivity) (mul_pos h₀ h₁).le)
  rw [(trade (1/64) h).1, (trade (1/64) h).2]
  constructor <;> linarith

/-- Inside the buffer even doubling the outward move leaves inward drift. -/
theorem inward (hn : 1 ≤ n) (hk : 28*n ≤ k) (ht : k ≤ 30*n) (hs : k+l = 32*n) :
    2 * (law (1/64) k l).down ≤ (law (1/64) k l).up := by
  have h₀ : 0 < k+l := by linarith
  have h₁ : 0 < k+l-1 := by linarith
  have h₂ : 0 < k+l-2 := by linarith
  have a : (2*n)*(20*n) ≤ l*(k-1-2*(l-1)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have b : (k-1)*(k-2) ≤ (30*n)*(30*n) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have c : 0 ≤ l*(l-1)*(l-2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have d : 0 ≤ k * (63*l*(k-1-2*(l-1)) - 2*(k-1)*(k-2)) :=
    mul_nonneg (by linarith) (by nlinarith)
  simp only [up,down,law,mixed,same,total,add_comm l k]
  field_simp
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [c,d]

end Distinctions.Observer.Recruit

