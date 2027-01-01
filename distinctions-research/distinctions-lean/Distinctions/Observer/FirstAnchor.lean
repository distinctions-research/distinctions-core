module

public import Distinctions.Observer.FirstHistory

@[expose] public section

/-!
# Two measured columns supply the anchors

Take two unit vectors of the common input plane. They need not be
orthogonal. Their parallelogram has area at most one by Cauchy–Schwarz.
The ideal output spinors need only have the stipulated area in absolute
value, since two independent phases leave that area unchanged.
-/

noncomputable section
namespace Distinctions.Observer.FirstRows

open Matrix Finset FirstCorner FirstDecision

private def pairCols (x y : Bool → ℂ) : Mat :=
  Matrix.of fun i j => if j then y i else x i

private theorem input_area {x y : Bool → ℂ} (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) : ‖area (pairCols x y)‖ ≤ 1 := by
  let v : Bool → ℂ := fun i => if i then -y false else y true
  have hv : ∑ i, ‖v i‖^2 = 1 := by
    rw [show (1:ℝ) = (star y ⬝ᵥ y).re by rw [hy,Complex.one_re],norm_sum]
    simp [Fintype.sum_bool,v,add_comm]
  have hc := PartnerChange.cs x v
  rw [← norm_sum,hx,Complex.one_re,hv,one_mul] at hc
  have he : area (pairCols x y) = ∑ i, x i * v i := by
    simp [area,pairCols,Fintype.sum_bool,v]
    ring
  rw [he]
  nlinarith

private theorem output_entry {U : Write} {x : Bool → ℂ}
    (hu : Uᴴ*U = 1) (hx : star x ⬝ᵥ x = 1) (i : Word) : ‖(U *ᵥ x) i‖ ≤ 1 := by
  have hm := FirstCorner.length hu hx
  unfold weight at hm
  have h : ‖(U *ᵥ x) i‖^2 ≤ ∑ j, ‖(U *ᵥ x) j‖^2 :=
    single_le_sum (f := fun j => ‖(U *ᵥ x) j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

theorem place {U : Write} {a : Bool} {x y : Bool → ℂ} {P Q : Mat} {d : ℝ}
    (hu : Uᴴ*U = 1) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1)
    (hp : Small P) (hq : Small Q)
    (ha : 46/100 ≤ ‖P false a * Q true a - Q false a * P true a‖)
    (hf : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, ‖(U *ᵥ x) (a,i) - P i a * z‖ ≤ 4*d)
    (hg : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, ‖(U *ᵥ y) (a,i) - Q i a * z‖ ≤ 4*d) :
    Anchored (restrict a U) d := by
  obtain ⟨z,hz,hf⟩ := hf
  obtain ⟨w,hw,hg⟩ := hg
  let Y := pairCols (fun i => P i a * z) (fun i => Q i a * w)
  refine ⟨pairCols x y,Y,input_area hx hy,?_,?_,?_,?_⟩
  · intro i j
    cases j
    · exact output_entry hu hx (a,i)
    · exact output_entry hu hy (a,i)
  · intro i j
    cases j
    · change ‖P i a * z‖ ≤ 1
      rw [norm_mul,hz,mul_one]
      exact hp i a
    · change ‖Q i a * w‖ ≤ 1
      rw [norm_mul,hw,mul_one]
      exact hq i a
  · have he : area Y = (P false a * Q true a - Q false a * P true a) * z * w := by
      simp [Y,area,pairCols]
      ring
    rwa [he,norm_mul,norm_mul,hz,hw,mul_one,mul_one]
  · intro i j
    cases j
    · exact hf i
    · exact hg i

end Distinctions.Observer.FirstRows
