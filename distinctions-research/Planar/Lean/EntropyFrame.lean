module

public import Entropy

@[expose] public section

/-! Sum the scalar inequalities over ordered pairs, including the diagonal. -/
noncomputable section
open Finset
namespace Distinctions

def entropy {ι : Type} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (-((1 + (a i*a j + b i*b j))/2) * Real.log ((1 + (a i*a j + b i*b j))/2))

theorem entropy_upper (q : ℕ) (p : ℝ) (hp : 0 < p) (x y a b : Fin (2*q+1) → ℝ)
    (hd : ∀ i j, 1 + a i * a j + b i * b j = 2*(x i*x j + y i*y j)^2) :
    (2*(q:ℝ)+1)^2 + (∑ i, a i)^2 + (∑ i, b i)^2 + (2-p)*entropy a b ≤
    2*E q p x y := by
  let w := fun i j => a i*a j + b i*b j
  let d := fun i j => x i*x j + y i*y j
  have pair (i j) :
      1 + w i j + (2-p) * (-((1 + w i j)/2) * Real.log ((1 + w i j)/2)) ≤
      2 * |d i j| ^ p := by
    have hz : (1+w i j)/2 = (d i j)^2 := by
      dsimp [w,d]
      linarith only [hd i j]
    have hr : |d i j| ^ p = ((d i j)^2:ℝ)^(p/2) := by
      rw [← sq_abs (d i j), ← Real.rpow_natCast_mul (abs_nonneg (d i j))]
      norm_num
      ring_nf
    rw [hr,hz]
    linarith only [hz, rpow_tangent ((d i j)^2) p (sq_nonneg _) hp]
  have dot : (∑ i, ∑ j, w i j) = (∑ i, a i)^2 + (∑ i, b i)^2 := by
    simp only [w, sum_add_distrib, ← mul_sum, ← sum_mul, sq]
  have card : (∑ _ : Fin (2*q+1), ∑ _ : Fin (2*q+1), (1:ℝ)) = (2*(q:ℝ)+1)^2 := by
    simp [sq]
    ring
  have whole := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => pair i j
  simp only [sum_add_distrib, ← mul_sum] at whole
  rw [dot,card,←add_assoc] at whole
  exact whole

theorem entropy_lower {ι : Type} [Fintype ι] (a b : ι → ℝ) (hu : ∀ i, (a i)^2+(b i)^2=1) :
    Real.log 2/2 * (∑ i, ∑ j, (1-(a i*a j+b i*b j)^2)) -
    (1-Real.log 2)/2 * (∑ i, ∑ j, (a i*a j+b i*b j)*(1-(a i*a j+b i*b j)^2)) +
    (3/4-Real.log 2)*(∑ i, ∑ j,(a i*a j+b i*b j)^2*(1-(a i*a j+b i*b j)^2)) ≤
    entropy a b := by
  unfold entropy
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have lo : -1 ≤ a i*a j+b i*b j := by
    linarith only [hu i, hu j, sq_nonneg (a i+a j),sq_nonneg (b i+b j)]
  have hi : a i*a j+b i*b j ≤ 1 := by
    linarith only [hu i, hu j, sq_nonneg (a i-a j),sq_nonneg (b i-b j)]
  exact le_trans (le_of_eq (by ring)) (entropy_scalar _ lo hi)

end Distinctions
