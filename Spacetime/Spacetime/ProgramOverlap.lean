module
public import Spacetime.ProgramCost

/-!
# Cost of partially distinguishable return labels

Charge each squared return amplitude divided by its own absolute Gram row
sum. No independence or partition of the alternatives is needed.
-/
@[expose] public section
noncomputable section
namespace ProgramOverlap
open scoped ComplexInnerProductSpace
open Finset Distinctions.Recursion.C12
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype X]

def row (v : X → H) (i : X) := ∑ j, ‖⟪v i, v j⟫‖

theorem nonneg (v : X → H) (i : X) : 0 ≤ row v i :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem gram (v : X → H) (c : X → ℂ) :
    ‖∑ i, c i • v i‖ ^ 2 ≤ ∑ i, ‖c i‖ ^ 2 * row v i := by
  let w := ∑ i, c i • v i
  have first : ‖w‖ ^ 2 = ‖∑ i, ∑ j, star (c i) * (c j * ⟪v i, v j⟫)‖ := by
    have a : ⟪w,w⟫ = ∑ i, ∑ j, star (c i) * (c j * ⟪v i, v j⟫) := by
      unfold w
      rw [sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [inner_smul_left,inner_smul_right]
      rfl
    rw [← a, inner_self_eq_norm_sq_to_K, norm_pow]
    change ‖w‖ ^ 2 = ‖(‖w‖ : ℂ)‖ ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let f := fun i j => ‖c i‖ ^ 2 * ‖⟪v i, v j⟫‖
  rw [first]
  calc
    _ ≤ ∑ i, ∑ j, (f i j + f j i) / 2 := by
      apply norm_sum_le_of_le
      intro i _
      apply norm_sum_le_of_le
      intro j _
      dsimp only [f]
      have sym : ‖⟪v j,v i⟫‖ = ‖⟪v i,v j⟫‖ := by
        rw [← inner_conj_symm, RCLike.norm_conj]
      rw [sym, norm_mul, norm_mul, norm_star]
      linarith [mul_nonneg (sq_nonneg (‖c i‖ - ‖c j‖)) (norm_nonneg ⟪v i,v j⟫)]
    _ = ∑ i, ‖c i‖ ^ 2 * row v i := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i j => f j i)]
      simp only [f, row, ← Finset.mul_sum]
      ring

theorem weighted (v : X → H) (u : H) :
    (∑ i, ‖⟪v i,u⟫‖ ^ 2 / row v i) ≤ ‖u‖ ^ 2 := by
  let c := fun i => ⟪v i,u⟫ / (row v i : ℂ)
  let w := ∑ i, c i • v i
  let D := ∑ i, ‖⟪v i,u⟫‖ ^ 2 / row v i
  have mass : ‖w‖ ^ 2 ≤ D := by
    refine (gram v c).trans (le_of_eq (sum_congr rfl ?_))
    intro i _
    dsimp only [c]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nonneg v i)]
    by_cases e : row v i = 0
    · simp [e]
    field_simp
  have eval : ⟪w,u⟫ = (D : ℂ) := by
    simp only [w,D,c,sum_inner,inner_smul_left,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
  have nn : 0 ≤ D := (sq_nonneg _).trans mass
  have t := norm_inner_le_norm (𝕜 := ℂ) w u
  rw [eval,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn] at t
  have h : D ^ 2 ≤ D * ‖u‖ ^ 2 := by
    have f := pow_le_pow_left₀ nn t 2
    rw [mul_pow] at f
    exact f.trans (mul_le_mul_of_nonneg_right mass (sq_nonneg _))
  change D ≤ _
  rcases nn.eq_or_lt with e|e
  · rw [← e];exact sq_nonneg _
  · rw [sq] at h
    exact (mul_le_mul_iff_right₀ e).mp h

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]

theorem capacity (p : X → P) (hp : ∀ i, ‖p i‖ = 1)
    (T : P →ₗᵢ[ℂ] H) (v : X → H) :
    ∑ i, ‖⟪v i,T (p i)⟫‖ ^ 2 / row v i ≤ (Module.finrank ℂ P : ℝ) := by
  let b := stdOrthonormalBasis ℂ P
  calc
    _ ≤ ∑ i, ∑ j, ‖⟪v i,T (b j)⟫‖ ^ 2 / row v i := by
      apply sum_le_sum
      intro i _
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right
        (program_overlap_le_basis b T (p i) (hp i) (v i)) (nonneg v i)
    _ = ∑ j, ∑ i, ‖⟪v i,T (b j)⟫‖ ^ 2 / row v i := sum_comm
    _ ≤ ∑ _ : Fin (Module.finrank ℂ P), (1:ℝ) := by
      apply sum_le_sum
      intro j _
      simpa only [T.norm_map,b.orthonormal.norm_eq_one,one_pow] using weighted v (T (b j))
    _ = _ := by simp

/-- No exact orthogonality assumption on the return labels. -/
theorem partial_cost (p : X → P) (hp : ∀ i, ‖p i‖ = 1) (V : P →ₗᵢ[ℂ] H)
    (A : H →ₗᵢ[ℂ] H) (R : X → H →ₗᵢ[ℂ] H)
    (K : X → Submodule ℂ H) [∀ i, (K i).HasOrthogonalProjection]
    (agree : ∀ i u, u ∈ K i → R i u = A u) :
    ∑ i, (max 0 (2 * ‖(K i).starProjection (V (p i))‖ ^ 2 - 1)) ^ 2 /
      row (fun j => R j (V (p j))) i ≤ (Module.finrank ℂ P : ℝ) := by
  refine le_trans ?_ (capacity p hp (A.comp V) (fun i => R i (V (p i))))
  refine sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (nonneg _ _)
  exact pow_le_pow_left₀ (le_max_left _ _)
    (probe_amplitude A (R i) (K i) (agree i) (V (p i)) (by rw [V.norm_map,hp])) 2

/-- Direct test on the target subspaces, without a common probe. -/
def direction (K : Submodule ℂ H) [K.HasOrthogonalProjection] (u : H) :=
  (‖K.starProjection u‖ : ℂ)⁻¹ • K.starProjection u

theorem direction_le (K : Submodule ℂ H) [K.HasOrthogonalProjection] (u : H) :
    ‖direction K u‖ ≤ 1 := by
  rw [direction, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  by_cases e : ‖K.starProjection u‖ = 0
  · simp [e]
  · rw [inv_mul_cancel₀ e]

theorem direction_inner (K : Submodule ℂ H) [K.HasOrthogonalProjection] (u : H) :
    ‖⟪direction K u, u⟫‖ = ‖K.starProjection u‖ := by
  have h := inner_eq_zero_symm.mp
    (Submodule.starProjection_inner_eq_zero u _ (K.starProjection_apply_mem u))
  rw [inner_sub_right,sub_eq_zero] at h
  rw [direction, inner_smul_left, h, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj,
    norm_inv, norm_pow]
  change ‖(‖K.starProjection u‖ : ℂ)‖⁻¹ * ‖(‖K.starProjection u‖ : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  by_cases e : ‖K.starProjection u‖ = 0
  · simp [e]
  field_simp

theorem direct (p : X → P) (hp : ∀ i, ‖p i‖ = 1) (T : P →ₗᵢ[ℂ] H)
    (K : X → Submodule ℂ H) [∀ i, (K i).HasOrthogonalProjection]
    (g : X → X → ℝ)
    (overlap : ∀ i j y z, y ∈ K i → z ∈ K j → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖⟪y,z⟫‖ ≤ g i j) :
    ∑ i, ‖(K i).starProjection (T (p i))‖ ^ 2 / (∑ j, g i j) ≤
      (Module.finrank ℂ P : ℝ) := by
  let v := fun i => direction (K i) (T (p i))
  have mem (i) : v i ∈ K i :=
    (K i).smul_mem _ ((K i).starProjection_apply_mem _)
  have top (i) : row v i ≤ ∑ j, g i j := sum_le_sum fun j _ =>
    overlap i j _ _ (mem i) (mem j) (direction_le ..) (direction_le ..)
  refine le_trans ?_ (capacity p hp T v)
  refine sum_le_sum fun i _ => ?_
  have same : ‖⟪v i,T (p i)⟫‖ = ‖(K i).starProjection (T (p i))‖ := direction_inner ..
  rw [same]
  by_cases h : (K i).starProjection (T (p i)) = 0
  · simp [h]
  have hi : 0 < ‖v i‖ := by
    apply norm_pos_iff.mpr
    intro z
    simp [z] at same
    exact h (norm_eq_zero.mp same.symm)
  have hr : 0 < row v i := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j => ‖⟪v i,v j⟫‖)
      (fun _ _ => norm_nonneg _) (mem_univ i))
    rw [inner_self_eq_norm_sq_to_K,norm_pow]
    apply pow_pos
    change 0 < ‖(‖v i‖ : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi]
    exact hi
  exact div_le_div_of_nonneg_left (sq_nonneg _) hr (top i)
end ProgramOverlap
