module

public import Distinctions.Observer.RefillFidelity

@[expose] public section

/-!
# A two-port report

Condition on a choice between port zero and port one. Their signs
agree on coordinate zero. Thus the sum and difference of the two
trace amplitudes isolate that coordinate and the last two coordinates
respectively. A change to sum and difference on those last two
columns exposes the unequal lengths of the projected directions.
-/

noncomputable section
namespace Distinctions.Observer.Refill

open Matrix Finset
variable {L : Type} [Fintype L]

def binaryScore (B : L → Box) : ℝ :=
  (∑ i, (‖(B i * kick 0 * planeProj).trace‖^2 +
          ‖(B i * kick 1 * planeProj).trace‖^2)) / 8

private theorem para (a b : ℂ) :
    ‖a+b‖^2 + ‖a-b‖^2 = 2*(‖a‖^2+‖b‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem split (B : L → Box) :
    binaryScore B =
      ((∑ i, ‖amplitude (B i) 0‖^2) +
       (∑ i, ‖amplitude (B i) 1 + amplitude (B i) 2‖^2))/4 := by
  have f (M : Box) :
      ‖(M * kick 0 * planeProj).trace‖^2 + ‖(M * kick 1 * planeProj).trace‖^2 =
        2*(‖amplitude M 0‖^2 + ‖amplitude M 1 + amplitude M 2‖^2) := by
    rw [full_trace,full_trace,← para]
    norm_num [sign,inside,Fin.sum_univ_succ,sub_eq_add_neg,neg_add]
  unfold binaryScore
  simp_rw [f]
  rw [← mul_sum,sum_add_distrib]
  ring

def weight (x : Vec) := (star x ⬝ᵥ x).re

private theorem schwarz (x y : Vec) :
    ‖star x ⬝ᵥ y‖^2 ≤ weight x * weight y := by
  unfold weight
  rw [norm_sum,norm_sum]
  simpa only [dotProduct,Pi.star_apply,norm_star] using
    PartnerChange.cs (star x) y

private theorem lt₁ : (1 : Slot) ≠ 2 := by decide
private theorem lt₂ : (2 : Slot) ≠ 1 := by decide

theorem plus_length : weight (vertex 1 + vertex 2) = 2/3 := by
  unfold weight
  rw [star_add,add_dotProduct,dotProduct_add,dotProduct_add]
  norm_num [trine,lt₁,lt₂]

theorem minus_length : weight (vertex 1 - vertex 2) = 2 := by
  unfold weight
  rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  norm_num [trine,lt₁,lt₂]

private theorem gram {B : L → Box} (h : Complete B) (j k : Slot) :
    ∑ i, star (column (B i) j) ⬝ᵥ column (B i) k = if j = k then 1 else 0 := by
  have he := congrArg (fun M : Box => M j k) h
  simpa only [Matrix.sum_apply,mul_apply,conjTranspose_apply,dotProduct,
      Pi.star_apply,column,Matrix.one_apply] using he

private theorem plus_mass {B : L → Box} (h : Complete B) :
    ∑ i, weight (column (B i) 1 + column (B i) 2) = 2 := by
  unfold weight
  rw [← Complex.re_sum]
  simp only [star_add,add_dotProduct,dotProduct_add,sum_add_distrib,gram h]
  norm_num [lt₁,lt₂]

private theorem minus_mass {B : L → Box} (h : Complete B) :
    ∑ i, weight (column (B i) 1 - column (B i) 2) = 2 := by
  unfold weight
  rw [← Complex.re_sum]
  simp only [star_sub,sub_dotProduct,dotProduct_sub,sum_sub_distrib,gram h]
  norm_num [lt₁,lt₂]

private def plus (M : Box) :=
  star (vertex 1 + vertex 2) ⬝ᵥ (column M 1 + column M 2)

private def minus (M : Box) :=
  star (vertex 1 - vertex 2) ⬝ᵥ (column M 1 - column M 2)

theorem double (M : Box) :
    plus M + minus M = 2 * (amplitude M 1 + amplitude M 2) := by
  simp only [plus,minus,amplitude,star_add,star_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub]
  ring

private theorem plus_sq {B : L → Box} (h : Complete B) : ∑ i, ‖plus (B i)‖^2 ≤ 4/3 := by
  refine le_trans (sum_le_sum (s := univ) (fun i _ =>
    schwarz (vertex 1 + vertex 2) (column (B i) 1 + column (B i) 2))) ?_
  rw [← mul_sum,plus_length,plus_mass h]
  norm_num

private theorem minus_sq {B : L → Box} (h : Complete B) : ∑ i, ‖minus (B i)‖^2 ≤ 4 := by
  refine le_trans (sum_le_sum (s := univ) (fun i _ =>
    schwarz (vertex 1 - vertex 2) (column (B i) 1 - column (B i) 2))) ?_
  rw [← mul_sum,minus_length,minus_mass h]
  norm_num

theorem paired_upper {B : L → Box} (h : Complete B) :
    binaryScore B ≤ (1+1/Real.sqrt 3)/2 := by
  have hz : ∑ i, ‖amplitude (B i) 0‖^2 ≤ 2/3 := by
    refine le_trans (sum_le_sum fun i _ => single (B i) 0) ?_
    rw [← mul_sum,mass h,mul_one]
  have hq := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => ‖plus (B i)‖) (fun i => ‖minus (B i)‖)
  have ht := hq.trans (mul_le_mul (plus_sq h) (minus_sq h) (by positivity) (by norm_num))
  have hu : (∑ i, ‖plus (B i)‖ * ‖minus (B i)‖) ≤ 4 / Real.sqrt 3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    exact ht.trans (by norm_num)
  have g (i : L) :
      4 * ‖amplitude (B i) 1 + amplitude (B i) 2‖^2 ≤
      ‖plus (B i)‖^2 + ‖minus (B i)‖^2 + 2*(‖plus (B i)‖ * ‖minus (B i)‖) := by
    have hg := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (plus (B i)) (minus (B i))) 2
    rw [double,norm_mul,mul_pow] at hg
    norm_num at hg
    linarith
  have hg := sum_le_sum (s := univ) fun i _ => g i
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum] at hg
  rw [split]
  rw [show 4 / Real.sqrt 3 = 4*(1 / Real.sqrt 3) by ring] at hu
  linarith only [hg,hz,hu,plus_sq h,minus_sq h]

end Distinctions.Observer.Refill
