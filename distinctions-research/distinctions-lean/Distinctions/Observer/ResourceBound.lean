module

public import Distinctions.Observer.SeparatedRead

@[expose] public section

/-!
# A lower bound for exchanged ancillary indices

In each off-diagonal pair the two vectors are orthogonal. Positivity
of the effect on their sum and of its complement on their difference
bounds the two crossed terms together. The diagonal costs nothing.
-/

namespace Distinctions.Observer.Resource

open Matrix Finset
open scoped ComplexOrder

theorem pair {J : Type} [Fintype J] [DecidableEq J] {T : Matrix J J ℂ}
    (h : T.PosSemidef) (hc : (1-T).PosSemidef) {x y : J → ℂ}
    (hx : star x ⬝ᵥ x = 3) (hy : star y ⬝ᵥ y = 3)
    (hz : star x ⬝ᵥ y = 0) (hw : star y ⬝ᵥ x = 0) :
    -3 ≤ (star x ⬝ᵥ (T *ᵥ y)).re + (star y ⬝ᵥ (T *ᵥ x)).re := by
  have hp := h.re_dotProduct_nonneg (x+y)
  have hm := hc.re_dotProduct_nonneg (x-y)
  simp only [star_add,mulVec_add,add_dotProduct,dotProduct_add,Complex.add_re] at hp
  rw [sub_mulVec,one_mulVec] at hm
  simp only [star_sub,mulVec_sub,sub_dotProduct,dotProduct_sub,hx,hy,hz,hw,
    Complex.sub_re,Complex.zero_re] at hm
  norm_num at hp hm
  linarith

theorem bound {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Nonempty K] {T : Matrix J J ℂ} (h : T.PosSemidef) (hc : (1-T).PosSemidef)
    (v : K → K → J → ℂ) (hv : ∀ a b, star (v a b) ⬝ᵥ v a b = (3:ℂ))
    (ho : ∀ a b, a ≠ b → star (v a b) ⬝ᵥ v b a = (0:ℂ)) :
    -(3 * ((Fintype.card K : ℝ) - 1) / 2) ≤
      (∑ a, ∑ b, (star (v a b) ⬝ᵥ (T *ᵥ v b a)).re) / Fintype.card K := by
  let f := fun a b => (star (v a b) ⬝ᵥ (T *ᵥ v b a)).re
  have hp (a b : K) : -3 + (if a = b then 3 else 0 : ℝ) ≤ f a b + f b a := by
    by_cases he : a = b
    · subst b
      rw [if_pos rfl,neg_add_cancel]
      exact add_nonneg (h.re_dotProduct_nonneg _) (h.re_dotProduct_nonneg _)
    · rw [if_neg he,add_zero]
      exact pair h hc (hv a b) (hv b a) (ho a b he) (ho b a (Ne.symm he))
  have hs := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => hp a b
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have sw : ∑ a, ∑ b, f b a = ∑ a, ∑ b, f a b := sum_comm
  rw [sw] at hs
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at hs
  have ht : (0 : ℝ) < Fintype.card K := by positivity
  apply (le_div_iff₀ ht).mpr
  change _ ≤ ∑ a, ∑ b, f a b
  linarith

end Distinctions.Observer.Resource
