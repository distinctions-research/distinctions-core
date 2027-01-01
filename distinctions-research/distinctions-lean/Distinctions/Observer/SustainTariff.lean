module

public import Distinctions.Observer.SustainKernel

@[expose] public section

noncomputable section
namespace Distinctions.Observer.Recruit
open Law

/-! Expected income after charging for the change in squared alignment.
The residual is a single square, even at finite population size. -/

def target (e N : ℝ) := N^2-4*e*(N-1)*(N-2)
def price (e N : ℝ) := 3*(1-4*e)*(N-2)/2
def benchmark (e N : ℝ) := (1-15*e+24*e^2)/2 + 6*e*(1-4*e)/N
def gain (w : Law) (M : ℝ) := 4*M*(w.up-w.down) + 4*(w.up+w.down)

theorem residual {k l : ℝ} (e : ℝ) (h : 2 < k+l) :
    let w := law e k l
    let N := k+l
    target e N * (3*w.net-1) + price e N * gain w (k-l) =
      target e N * benchmark e N + 4*price e N*(w.up+w.down) -
      (3*(1-4*e)/(4*N*(N-1)))*((k-l)^2-target e N)^2 := by
  let w := law e k l
  let N := k+l
  have a : 0 < N := by unfold N; linarith
  have b : 0 < N-1 := by unfold N; linarith
  have c : 0 < N-2 := by unfold N; linarith
  have p : 3*w.net-1 = benchmark e N + 3*(1-4*e)/(4*N*(N-1))*((k-l)^2-target e N) := by
    rw [show w.net = ((1-4*e)*agree k l+e)/2 from current e h, agree, benchmark,target]
    change 3*(((1-4*e)*(1-2*k*l/(N*(N-1)))+e)/2)-1 = _
    field_simp
    unfold N
    ring
  have d : price e N * (4*(k-l)*(w.up-w.down)) =
      -(3*(1-4*e)/(4*N*(N-1)))*(k-l)^2*((k-l)^2-target e N) := by
    have t : 2*(w.up-w.down) = (k-l)/N * (k*l/((N-1)*(N-2))-e) := drift e h
    rw [show (4:ℝ)*(k-l) = 2*(k-l)*2 by ring, mul_assoc (2*(k-l)) 2, t,price,target]
    field_simp
    unfold N
    ring
  change target e N * (3*w.net-1) + price e N * gain w (k-l) = _
  rw [p, gain, mul_add (price _ _),d]
  change _ = target e N * benchmark e N + 4*price e N*(w.up+w.down) -
      (3*(1-4*e)/(4*N*(N-1)))*((k-l)^2-target e N)^2
  ring


theorem Law.mobile {w : Law} (hw : w.valid) : w.up + w.down ≤ 1 := by
  unfold valid idle sale buy at hw
  obtain ⟨_,_,_,_,_,_,_⟩ := hw
  unfold up down
  linarith

theorem deficit {k l : ℝ} (h : 128 ≤ k+l) (hw : (law (1/10) k l).valid) :
    let w := law (1/10) k l
    let N := k+l
    target (1/10) N * (3*w.net-1) + price (1/10) N * gain w (k-l) ≤
      -(target (1/10) N)/16 := by
  let N := k+l
  have h₀ : 128 ≤ N := h
  have ht : 0 < N := by linarith
  have a : (3:ℝ)/5*N^2 ≤ target (1/10) N := by unfold target; nlinarith
  have b : 0 ≤ price (1/10) N := by unfold price; linarith
  have c : benchmark (1/10) N ≤ -1/8 := by
    unfold benchmark
    rw [← le_sub_iff_add_le', div_le_iff₀ ht]
    linarith
  have d : 4*price (1/10) N ≤ target (1/10) N/16 := by
    unfold price
    nlinarith
  have f : 0 ≤ 3*(1-4*(1/10:ℝ))/(4*N*(N-1))*((k-l)^2-target (1/10) N)^2 :=
    mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))) (sq_nonneg _)
  dsimp only
  rw [residual (1/10) (by linarith : 2 < k+l)]
  have r := mul_le_mul_of_nonneg_left c (show 0 ≤ target (1/10) N by nlinarith)
  have s := mul_le_mul_of_nonneg_left (Law.mobile hw) b
  unfold N at *
  linarith only [f,r,s,d]

end Distinctions.Observer.Recruit
