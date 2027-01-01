module

public import Basic

@[expose] public section

/-!
# Principal coordinates for a planar doubled-angle frame

The doubled frame is rotated so that its cross moment vanishes and its
second coordinate has the smaller squared norm. Everything is algebraic.
-/
open Finset
namespace Distinctions

/-- Construct a half-angle without choosing angular coordinates. -/
private theorem half_turn {C D : ℝ} (h : C^2 + D^2 = 1) :
    ∃ c d : ℝ, c^2+d^2 = 1 ∧ c^2-d^2 = C ∧ 2*c*d = D := by
  have hi : -1 ≤ C := by nlinarith only [h,sq_nonneg D,sq_nonneg (C+1)]
  have hj : C ≤ 1 := by nlinarith only [h,sq_nonneg D,sq_nonneg (C-1)]
  let c := Real.sqrt ((1+C)/2)
  let d := Real.sqrt ((1-C)/2)
  have h₁ : c^2 = (1+C)/2 := Real.sq_sqrt (by linarith)
  have h₂ : d^2 = (1-C)/2 := Real.sq_sqrt (by linarith)
  have h₃ : (2*c*d)^2 = D^2 := by
    rw [mul_pow,mul_pow,h₁,h₂]
    linarith only [h]
  have hm : (2*c*d-D)*(2*c*d+D) = 0 := by
    linarith only [h₃]
  rcases mul_eq_zero.mp hm with hp|hn
  · exact ⟨c,d, by linarith only [h₁,h₂], by linarith only [h₁,h₂], sub_eq_zero.mp hp⟩
  · exact ⟨c,-d, by linarith only [h₁,h₂], by linarith only [h₁,h₂], by linarith only [hn]⟩

/-- Rotate the moment pair (A,B) onto the nonnegative horizontal axis,
even if both moments vanish. -/
private theorem align_moments (A B : ℝ) :
    ∃ c d : ℝ, c^2+d^2 = 1 ∧ (c^2-d^2)*B=2*c*d*A ∧
      0 ≤ (c^2-d^2)*A + 2*c*d*B := by
  let r := Real.sqrt (A^2+B^2)
  have hr : r^2 = A^2 + B^2 := Real.sq_sqrt (by positivity)
  rcases (Real.sqrt_nonneg (A^2+B^2)).eq_or_lt with hz|hp
  · change 0 = r at hz
    have hA : A = 0 := by nlinarith only [hr,hz,sq_nonneg B]
    have hB : B = 0 := by nlinarith only [hr,hz,sq_nonneg A]
    exact ⟨1,0,by norm_num,by simp [hA,hB],by simp [hA,hB]⟩
  · change 0 < r at hp
    have h : (A/r)^2 + (B/r)^2 = 1 := by
      rw [div_pow,div_pow,← add_div,← hr,div_self (by positivity)]
    obtain ⟨c,d,hcd,hA,hB⟩ := half_turn h
    refine ⟨c,d,hcd,?_,?_⟩
    · rw [hA,hB]
      ring
    · rw [hA,hB]
      have : A/r*A+B/r*B = r := by
        field_simp
        linarith only [hr]
      rw [this]
      exact hp.le

/-- The doubled-angle frame has a choice of principal axes, with its
smaller eigenvalue equal to the squared transverse spread. -/
theorem principal_axes {ι : Type} [Fintype ι] (x y : ι → ℝ)
    (hu : ∀ i, (x i)^2 + (y i)^2 = 1) :
    ∃ a b : ι → ℝ, (∀ i, (a i)^2 + (b i)^2 = 1) ∧
      (∀ i j, 1 + a i * a j + b i * b j = 2*(x i*x j + y i*y j)^2) ∧
      (∑ i, a i*b i)=0 ∧ (∑ i, (b i)^2) ≤ (Fintype.card ι : ℝ)/2 := by
  let u := fun i => (x i)^2 - (y i)^2
  let v := fun i => 2*x i*y i
  have huv (i) : (u i)^2 + (v i)^2 = 1 := by
    dsimp [u,v]
    linear_combination ((x i)^2 + (y i)^2 + 1) * hu i
  let A := ∑ i, ((u i)^2-(v i)^2)
  let B := ∑ i, 2*u i*v i
  obtain ⟨c,d,hcd,hoff,hord⟩ := align_moments A B
  let a := fun i => c*u i+d*v i
  let b := fun i => c*v i-d*u i
  have hab (i) : (a i)^2+(b i)^2=1 := by
    dsimp only [a,b]
    linear_combination ((u i)^2+(v i)^2)*hcd + huv i
  refine ⟨a,b,hab,?_,?_,?_⟩
  · intro i j
    have hrot : a i*a j + b i*b j = u i*u j + v i*v j := by
      dsimp only [a,b]
      linear_combination (u i*u j + v i*v j)*hcd
    rw [add_assoc,hrot]
    dsimp only [u,v]
    linear_combination -((x j)^2+(y j)^2)*hu i - hu j
  · have hrot (i) : 2 * (a i*b i) =
        (c^2-d^2)*(2*u i*v i) - 2*c*d*((u i)^2-(v i)^2) := by
      dsimp only [a,b]
      ring
    have hsum := sum_congr (s₁:=univ) rfl (fun i _ => hrot i)
    rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
    change 2 * (∑ i, a i*b i) = (c^2-d^2)*B - 2*c*d*A at hsum
    linarith only [hoff,hsum]
  · have hrot (i) : (a i)^2-(b i)^2 =
        (c^2-d^2)*((u i)^2-(v i)^2) + 2*c*d*(2*u i*v i) := by
      dsimp only [a,b]
      ring
    have hsum := sum_congr (s₁:=univ) rfl (fun i _ => hrot i)
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hsum
    change (∑ i, (a i)^2) - (∑ i, (b i)^2) = (c^2-d^2)*A + 2*c*d*B at hsum
    have htotal := sum_congr (s₁:=univ) rfl (fun i _ => hab i)
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at htotal
    linarith only [hord,hsum,htotal]

end Distinctions
