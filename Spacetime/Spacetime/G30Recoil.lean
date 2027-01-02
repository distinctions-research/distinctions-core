module

public import Spacetime.Triangles

/-! G30 Pairing. Conditional on the second and fourth order coefficient
formulas, identify exactly what is forced on the reachable spectrum. -/
@[expose] public section
namespace G30
open Finset
variable {I : Type} [Fintype I]

theorem two_tests (w c : I → ℝ) (C p : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : 0 < p) (hc : 0 < C) :
    ((1-p)*C+p*(∑ i, w i*c i) = C ∧
      -p*C*(∑ i, w i*(c i-C)^2)/8 = 0) ↔
      (∑ i, w i*c i) = C ∧ ∀ i, 0 < w i → c i = C := by
  constructor
  · rintro ⟨h,k⟩
    have z : (∑ i, w i*(c i-C)^2) = 0 := by
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp k).resolve_right (by norm_num)) with bad|ok
      · exact False.elim ((mul_ne_zero (neg_ne_zero.mpr hp.ne') hc.ne') bad)
      · exact ok
    refine ⟨?_, ?_⟩
    · apply mul_left_cancel₀ hp.ne'
      linarith
    · intro i hi
      have a := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j) (sq_nonneg (c j-C)))).mp z i (mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp a).resolve_left hi.ne'))
  · rintro ⟨h,k⟩
    rw [h]
    have z : (∑ i, w i*(c i-C)^2) = 0 := by
      apply sum_eq_zero
      intro i _
      rcases (hw i).eq_or_lt with e|l
      · rw [← e, zero_mul]
      · simp [k i l]
    rw [z]
    constructor <;> ring

theorem curvature_alone :
    let c := fun i : Bool => if i then (2:ℝ) else 0
    (∑ i, 1/2*c i) = 1 ∧ (∑ i, 1/2*(c i-1)^2) = 1 := by
  intro c
  norm_num [c]
end G30
