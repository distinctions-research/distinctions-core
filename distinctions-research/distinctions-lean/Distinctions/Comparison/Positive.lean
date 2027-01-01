module

public import Distinctions.Comparison.Reciprocity
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# When Observers Compare, Theorem 1, I implies II

The argument tests arbitrary real coefficients directly. Repeated labels
and both signs are allowed. Passing from a larger group to the original
controls only uses the preservation of multiplication and inversion.
-/

namespace Distinctions.Comparison

variable {G H ι : Type*} [Group G] [Group H] {f : G → ℝ} {m : G}

theorem Replacement.kernel_symm (h : Replacement f m) (g : ι → G) (i j : ι) :
    kernel f g i j = kernel f g j i := by
  simpa [kernel] using h.reciprocal ((g i)⁻¹ * g j)

variable [Fintype ι]

theorem Replacement.positive (h : Replacement f m) (g : ι → G) :
    Positive (kernel f g) := by
  refine ⟨h.kernel_symm g,?_⟩
  intro x
  obtain ⟨d,b,hb,hd,hK⟩ := h.scaled g (s := 1/2) (by norm_num) (by norm_num)
  have hd' (i) : 0 < d i := lt_of_lt_of_le (by positivity) (hd i).1
  have hn := hK.test (fun i => x i / Real.sqrt (d i))
  apply hn.trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hz : kernel f g i j = 0
  · simp [hz]
  have he := hK.symm i j
  rw [h.kernel_symm g j i] at he
  have he' : d j = d i := mul_left_cancel₀ hz he
  rw [he',div_mul_div_comm,Real.mul_self_sqrt (hd' i).le]
  field_simp [(hd' i).ne']
  ring

theorem Positive.posSemidef {K : ι → ι → ℝ} (h : Positive K) :
    (Matrix.of K).PosSemidef := by
  refine ⟨Matrix.IsHermitian.ext (fun i j => by simpa using h.symm j i),?_⟩
  intro x
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,Matrix.of_apply,Finset.mul_sum]
  apply (h.test x).trans
  apply le_of_eq
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Replacement.posSemidef (h : Replacement f m) (g : ι → G) :
    (Matrix.of fun i j => f ((g i)⁻¹ * g j)).PosSemidef :=
  (h.positive g).posSemidef

/-- Pullback along a homomorphism includes the extension claim of Theorem 1. -/
theorem extension_positive {f₀ : H → ℝ} (φ : H →* G) (he : ∀ x, f (φ x) = f₀ x)
    (h : Replacement f m) (g : ι → H) :
    (Matrix.of fun i j => f₀ ((g i)⁻¹ * g j)).PosSemidef := by
  have hk : kernel f₀ g = kernel f (φ ∘ g) := by
    funext i j
    simp [kernel,← he]
  change (Matrix.of (kernel f₀ g)).PosSemidef
  rw [hk]
  exact (h.positive _).posSemidef

end Distinctions.Comparison
