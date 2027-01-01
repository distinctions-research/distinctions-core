module

public import Distinctions.Observer.FormationConfidence

@[expose] public section

/-!
# Two spectral bounds for the shared pair

The unnormalized Bell operator squares to the local dimension times itself.
Its partial transpose exchanges the two registers and squares to the identity.
Both statements give positive operators by factoring a scaled square.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange.ResourcePair

open Matrix SeparatedRead
open scoped ComplexOrder

variable {K : Type} [Fintype K]

private theorem scaled_psd (E : Joint K K) (t : ℝ) (ht : 0 < t)
    (hadj : Eᴴ = E) (hsq : E * E = (t : ℂ) • E) : E.PosSemidef := by
  let u : ℂ := (Real.sqrt t : ℂ)⁻¹
  have hu : star u = u := by simp [u,Complex.star_def]
  have hs : u*u*(t : ℂ) = 1 := by
    unfold u
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀]
    exact_mod_cast ht.ne'
  have h := posSemidef_conjTranspose_mul_self (u • E)
  rw [conjTranspose_smul, hu, hadj, Matrix.smul_mul, Matrix.mul_smul, hsq,
    smul_smul, smul_smul, hs, one_smul] at h
  exact h

variable [DecidableEq K] [Nonempty K]

/-- The Bell operator lies between zero and the dimension times the identity.
Its partial transpose lies between minus and plus the identity. -/
theorem pair_psd {B : Joint K K}
    (hB : ∀ i j, B i j = (if i.1 = i.2 then 1 else 0 : ℂ) *
      (if j.1 = j.2 then 1 else 0 : ℂ)) :
    B.PosSemidef ∧ (((Fintype.card K : ℂ) • (1 : Joint K K)) - B).PosSemidef ∧
      (1 + pt B).PosSemidef ∧ (1 - pt B).PosSemidef := by
  have hA : Bᴴ = B := by
    ext i j
    by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> simp [hB,hi,hj]
  have hM : B * B = (Fintype.card K : ℂ) • B := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
    by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;> simp [hB,hi,hj,ite_mul]
  have hswap (i j : K × K) : pt B i j = if j = i.swap then 1 else 0 := by
    change B (i.1,j.2) (j.1,i.2) = _
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    by_cases h : a = d
    · subst d
      simp [hB]
    · simp [hB,h,Ne.symm h]
  have hS : (pt B)ᴴ = pt B := by
    ext i j
    have he : i = j.swap ↔ j = i.swap := by
      constructor <;> rintro rfl <;> simp
    rw [conjTranspose_apply,hswap,hswap]
    by_cases h : j = i.swap <;> simp [he,h]
  have hW : pt B * pt B = 1 := by
    ext i j
    rw [mul_apply]
    simp only [hswap, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Prod.swap_swap, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      rfl
    · simp [hij,Ne.symm hij]
  refine ⟨?_,?_,?_,?_⟩
  · apply scaled_psd _ (Fintype.card K) (by positivity) hA
    simpa using hM
  · apply scaled_psd _ (Fintype.card K) (by positivity)
    · simp [hA,conjTranspose_smul]
    · simp only [Complex.ofReal_natCast,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,hM,smul_sub]
      abel
  · apply scaled_psd _ 2 (by norm_num)
    · simp [hS]
    · simp only [Complex.ofReal_ofNat,Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,
        Matrix.one_mul,hW,two_smul]
      abel
  · apply scaled_psd _ 2 (by norm_num)
    · simp [hS]
    · simp only [Complex.ofReal_ofNat,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,
        Matrix.one_mul,hW,two_smul]
      abel

end Distinctions.Observer.FormationExchange.ResourcePair
