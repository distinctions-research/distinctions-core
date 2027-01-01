module

public import Distinctions.Observer.FirstCornerBounds

@[expose] public section

/-!
# One corner survives

Nilpotency makes the product of the two corner amplitudes no larger
than the visible squared mass. Discard the smaller corner and at most
twice that mass lies outside the remaining matrix unit. This estimate
does not require a smallness threshold.
-/

noncomputable section
namespace Distinctions.Observer.FirstCorner

open Matrix

/-- The two possible logical orders in the rotated reset basis. -/
def Opposite (a b : Word) : Prop :=
  (a = zz ∧ b = oo) ∨ (a = oo ∧ b = zz)

theorem product {M : Box} (hn : M*M = 0) :
    ‖M zz oo‖ * ‖M oo zz‖ ≤ outside M := by
  have h := congrArg (fun N : Box => N zz zz) hn
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.zero_apply] at h
  have he : M zz oo * M oo zz =
      -(M zz zz * M zz zz + M zz zo * M zo zz + M zz oz * M oz zz) := by
    unfold zz oo oz zo at *
    linear_combination h
  rw [← norm_mul,he,norm_neg]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (le_refl _)).trans ?_
  simp only [norm_mul]
  unfold outside mass zz oo zo oz
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  nlinarith only [sq_nonneg (‖M zz zo‖ - ‖M zo zz‖),sq_nonneg (‖M zz oz‖ - ‖M oz zz‖),
    sq_nonneg ‖M zz zo‖,sq_nonneg ‖M zo zz‖,sq_nonneg ‖M zz oz‖,sq_nonneg ‖M oz zz‖,
    sq_nonneg ‖M zo zo‖,sq_nonneg ‖M zo oz‖,sq_nonneg ‖M zo oo‖,
    sq_nonneg ‖M oz zo‖,sq_nonneg ‖M oz oz‖,sq_nonneg ‖M oz oo‖,
    sq_nonneg ‖M oo zo‖,sq_nonneg ‖M oo oz‖,sq_nonneg ‖M oo oo‖]

theorem focus {M : Box} (hn : M*M = 0) :
    ∃ a b, Opposite a b ∧ mass M - ‖M a b‖^2 ≤ 2*outside M := by
  have hp := product hn
  unfold outside at *
  rcases le_total ‖M zz oo‖ ‖M oo zz‖ with h|h
  · refine ⟨oo,zz,Or.inr ⟨rfl,rfl⟩,?_⟩
    nlinarith only [hp,mul_le_mul_of_nonneg_left h (norm_nonneg (M zz oo))]
  · refine ⟨zz,oo,Or.inl ⟨rfl,rfl⟩,?_⟩
    nlinarith only [hp,mul_le_mul_of_nonneg_right h (norm_nonneg (M oo zz))]

/-- A stronger version of the single-corner estimate, with the original
normalization retained for use in the two-history argument. -/
theorem dominant {M : Box} {d e : ℝ} (hn : M*M = 0)
    (hm : 1/2 ≤ mass M) (he : 0 ≤ e) (hd : d^2 = 224*e)
    (hs : |d| ≤ 1/1000) (h : Probes M (2*Real.sqrt e)) :
    ∃ a b, Opposite a b ∧ 45/100 < ‖M a b‖ ∧ mass M - ‖M a b‖^2 ≤ 2*d^2 := by
  obtain ⟨a,b,o,hh⟩ := focus hn
  have ht := visible he h
  refine ⟨a,b,o,?_,by linarith⟩
  have hd' := pow_le_pow_left₀ (abs_nonneg d) hs 2
  rw [sq_abs] at hd'
  by_contra! hc
  nlinarith only [hm,ht,hd,hd',hh,pow_le_pow_left₀ (norm_nonneg (M a b)) hc 2]

end Distinctions.Observer.FirstCorner
