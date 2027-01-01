module

public import Basic

@[expose] public section

/-! The second, third and fourth moments of the doubled inner product. -/
namespace Distinctions
open Finset
variable {ι : Type} [Fintype ι]

private theorem dot2 (a b : ι → ℝ) :
    (∑ i, ∑ j, (a i*a j + b i*b j)^2) =
      1 * (∑ i, a i^2)^2 +
      2 * (∑ i, a i * b i)^2 +
      1 * (∑ i, b i^2)^2 := by
  have main (i j : ι) : (a i*a j + b i*b j)^2 =
      1 * ((a i^2) * (a j^2)) +
      2 * ((a i * b i) * (a j * b j)) +
      1 * ((b i^2) * (b j^2)) := by ring
  simp only [main, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

private theorem dot3 (a b : ι → ℝ) :
    (∑ i, ∑ j, (a i*a j + b i*b j)^3) =
      1 * (∑ i, a i^3)^2 +
      3 * (∑ i, a i^2 * b i)^2 +
      3 * (∑ i, a i * b i^2)^2 +
      1 * (∑ i, b i^3)^2 := by
  have main (i j : ι) : (a i*a j + b i*b j)^3 =
      1 * ((a i^3) * (a j^3)) +
      3 * ((a i^2 * b i) * (a j^2 * b j)) +
      3 * ((a i * b i^2) * (a j * b j^2)) +
      1 * ((b i^3) * (b j^3)) := by ring
  simp only [main, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

private theorem dot4 (a b : ι → ℝ) :
    (∑ i, ∑ j, (a i*a j + b i*b j)^4) =
      1 * (∑ i, a i^4)^2 +
      4 * (∑ i, a i^3 * b i)^2 +
      6 * (∑ i, a i^2 * b i^2)^2 +
      4 * (∑ i, a i * b i^3)^2 +
      1 * (∑ i, b i^4)^2 := by
  have main (i j : ι) : (a i*a j + b i*b j)^4 =
      1 * ((a i^4) * (a j^4)) +
      4 * ((a i^3 * b i) * (a j^3 * b j)) +
      6 * ((a i^2 * b i^2) * (a j^2 * b j^2)) +
      4 * ((a i * b i^3) * (a j * b j^3)) +
      1 * ((b i^4) * (b j^4)) := by ring
  simp only [main, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

private theorem axial {a b : ι → ℝ} (hu : ∀ i, (a i)^2 + (b i)^2 = 1) :
    (∑ i, (a i)^2) = (Fintype.card ι : ℝ) - ∑ i, (b i)^2 := by
  have h := sum_congr (s₁:=univ) rfl (fun i _ => hu i)
  rw [sum_add_distrib] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  linarith

theorem second_moment (a b : ι → ℝ) (hu : ∀ i, (a i)^2+(b i)^2=1)
    (ho : (∑ i, a i*b i) = 0) {m t : ℝ}
    (hm : m = (Fintype.card ι : ℝ)) (ht : t = ∑ i, (b i)^2) :
    (∑ i, ∑ j, (1-(a i*a j+b i*b j)^2)) = 2*t*(m-t) := by
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, dot2, axial hu, ho, hm, ht]
  ring

theorem third_moment (a b : ι → ℝ) (hu : ∀ i, (a i)^2+(b i)^2=1)
    (hs : (∑ i, a i)^2 + (∑ i, b i)^2 ≤ 1) {t : ℝ}
    (ht : t = ∑ i, (b i)^2) :
    (∑ i, ∑ j, (a i*a j+b i*b j)*(1-(a i*a j+b i*b j)^2)) ≤
      2*min t (1/8) := by
  have hsum : (∑ i, ∑ j, (a i*a j+b i*b j)) = (∑ i, a i)^2+(∑ i, b i)^2 := by
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sq]
  have ha : (∑ i, (a i)^3) + (∑ i, a i*(b i)^2) = ∑ i, a i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    linear_combination a i * hu i
  have hb : (∑ i, (a i)^2*b i) + (∑ i, (b i)^3) = ∑ i, b i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    linear_combination b i * hu i
  have exp3 (z : ℝ) : z*(1-z^2) = z-z^3 := by ring
  simp only [exp3, sum_sub_distrib, hsum, dot3]
  have mult : (∑ i, a i)*(∑ i, a i*(b i)^2)+(∑ i, b i)*(∑ i, (b i)^3) ≤ t := by
    rw [ht, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hh : (∑ j, a j)*a i+(∑ j, b j)*b i ≤ 1 := by
      linarith only [sq_nonneg ((∑ j, a j) - a i), sq_nonneg ((∑ j, b j) - b i), hs,hu i]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (b i))]
  rw [← ha, ← hb] at mult hs ⊢
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · linarith only [mult, sq_nonneg (∑ i, (a i)^2*b i), sq_nonneg (∑ i, a i*(b i)^2),
      sq_nonneg (∑ i, (b i)^3)]
  · linarith only [hs, sq_nonneg ((∑ i, (a i)^3)-3*(∑ i, a i*(b i)^2)),
      sq_nonneg ((∑ i, (b i)^3)-3*(∑ i, (a i)^2*b i))]

theorem fourth_moment (a b : ι → ℝ) (hu : ∀ i, (a i)^2+(b i)^2=1)
    (ho : (∑ i, a i*b i) = 0) {m t z : ℝ}
    (hm : m = (Fintype.card ι : ℝ)) (ht : t = ∑ i, (b i)^2)
    (hzt : ∀ i, z ≤ (a i)^2) (htm : 4*t ≤ m) :
    2*(m-4*t)*z*t ≤ (∑ i, ∑ j, (a i*a j+b i*b j)^2*(1-(a i*a j+b i*b j)^2)) := by
  let C := ∑ i, (a i)^2*(b i)^2
  let w := ∑ i, a i*(b i)^3
  have ac : (∑ i, (a i)^4) = m-t-C := by
    rw [hm,ht,← axial hu]
    unfold C
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    linear_combination (a i)^2 * hu i
  have bc : (∑ i, (b i)^4) = t-C := by
    rw [ht]
    unfold C
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    linear_combination (b i)^2 * hu i
  have hc : z*t ≤ C := by
    rw [ht, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hzt i) (sq_nonneg _)
  have w3 : (∑ i, (a i)^3*b i) = -w := by
    rw [eq_neg_iff_add_eq_zero, ← ho]
    unfold w
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    linear_combination (a i*b i)*hu i
  have hw : w^2 ≤ C*(t-C) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun i => a i*b i) (fun i => (b i)^2)
    simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_assoc] at h
    simp only [show ∀ x : ℝ, x * x^2 = x^3 by intro x; ring] at h
    rw [← bc]
    exact h
  have exp4 (d : ℝ) : d^2*(1-d^2) = d^2-d^4 := by ring
  have ha : (∑ i, (a i)^2) = m-t := by rw [hm,ht,axial hu]
  simp only [exp4, sum_sub_distrib, dot2, dot4, ha, ac, bc, w3, ho, ← ht]
  have aux := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr htm)
  unfold w C at *
  linarith only [hw,aux]

end Distinctions
