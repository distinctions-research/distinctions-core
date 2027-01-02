module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# C12, §§24–25. Program dimension from a single common probe

Use normalized Choi vectors. The same isometry `V` embeds every pure program
into the work, reference and environment space `H`. The probe `A` acts on
the output. On the target subspace `K x` (all environment vectors allowed)
it agrees with a reference action `R x`. Fidelity is the squared norm of
the orthogonal projection onto that subspace.

There is no need to construct the inverse processor. Test the probed
vectors directly against the return labels `R x (V (p x))` in the common
output space. These are the images of the input labels under the dilation
when the reference action commutes with the processor. The orthogonality
of these labels is a hypothesis. A frame estimate works as well.
-/

@[expose] public section
noncomputable section
namespace Distinctions.Recursion.C12
open scoped ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The two cross terms vanish separately because the maps agree on the
target and both preserve inner products. -/
theorem probe_decomposition (A R : H →ₗᵢ[ℂ] H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (hinter : ∀ u ∈ K, R u = A u) (w : H) :
    ⟪R w, A w⟫ = (↑‖K.starProjection w‖ : ℂ) ^ 2 +
      ⟪R (w - K.starProjection w), A (w - K.starProjection w)⟫ := by
  let t := K.starProjection w
  let e := w - t
  have h := hinter t (K.starProjection_apply_mem w)
  have he : ⟪e, t⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero w t (K.starProjection_apply_mem w)
  have het : ⟪R e, A t⟫ = 0 := by rw [← h, R.inner_map_map, he]
  have hte : ⟪R t, A e⟫ = 0 := by rw [h, A.inner_map_map, inner_eq_zero_symm.mp he]
  have htt : ⟪R t, A t⟫ = (↑‖t‖ : ℂ) ^ 2 := by
    rw [h, A.inner_map_map, inner_self_eq_norm_sq_to_K]
    rfl
  calc
    ⟪R w, A w⟫ = ⟪R (t + e), A (t + e)⟫ := by rw [show t + e = w from add_sub_cancel ..]
    _ = _ := by
      rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right,
        htt, het, hte, add_zero, zero_add]

/-- The residual term has norm at most the lost fidelity. -/
theorem probe_amplitude (A R : H →ₗᵢ[ℂ] H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (hinter : ∀ u ∈ K, R u = A u)
    (w : H) (hw : ‖w‖ = 1) :
    max 0 (2 * ‖K.starProjection w‖ ^ 2 - 1) ≤ ‖⟪R w, A w⟫‖ := by
  refine max_le (norm_nonneg _) ?_
  let e := w - K.starProjection w
  have hmass : 1 = ‖K.starProjection w‖ ^ 2 + ‖e‖ ^ 2 := by
    simpa only [Submodule.starProjection_orthogonal_val, hw, one_pow]
      using K.norm_sq_eq_add_norm_sq_starProjection w
  have herr : ‖⟪R e, A e⟫‖ ≤ ‖e‖ ^ 2 := by
    simpa only [R.norm_map, A.norm_map, sq] using norm_inner_le_norm (𝕜 := ℂ) (R e) (A e)
  have htri := norm_sub_norm_le ((↑‖K.starProjection w‖ : ℂ) ^ 2) (-⟪R e, A e⟫)
  rw [sub_neg_eq_add, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at htri
  rw [probe_decomposition A R K hinter w]
  exact le_trans (by linarith only [hmass, herr]) htri

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]

/-- A unit program cannot contribute more to a label than the entire
orthonormal basis of its program space contributes to that label. -/
theorem program_overlap_le_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ P)
    (T : P →ₗᵢ[ℂ] H) (p : P) (hp : ‖p‖ = 1) (v : H) :
    ‖⟪v, T p⟫‖ ^ 2 ≤ ∑ i, ‖⟪v, T (b i)⟫‖ ^ 2 := by
  have hsum : ⟪v, T p⟫ = ∑ i, ⟪b i, p⟫ * ⟪v, T (b i)⟫ := by
    calc
      _ = ⟪v, T (∑ i, ⟪b i, p⟫ • b i)⟫ := by rw [b.sum_repr']
      _ = _ := by simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  rw [hsum]
  calc
    _ ≤ (∑ i, ‖⟪b i, p⟫‖ * ‖⟪v, T (b i)⟫‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => ⟪b i, p⟫ * ⟪v, T (b i)⟫)
    _ ≤ (∑ i, ‖⟪b i, p⟫‖ ^ 2) * ∑ i, ‖⟪v, T (b i)⟫‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [b.sum_sq_norm_inner_right, hp, one_pow, one_mul]

variable {X : Type*} [Fintype X] [FiniteDimensional ℂ P]

/-- A frame estimate for the labels bounds the total squared overlap of
the individual test vectors with their assigned labels. -/
theorem program_capacity (p : X → P) (hp : ∀ x, ‖p x‖ = 1) (T : P →ₗᵢ[ℂ] H)
    (label : X → H) {B : ℝ} (hl : ∀ u : H, ∑ x, ‖⟪label x, u⟫‖ ^ 2 ≤ B * ‖u‖ ^ 2) :
    ∑ x, ‖⟪label x, T (p x)⟫‖ ^ 2 ≤ B * (Module.finrank ℂ P : ℝ) := by
  let b := stdOrthonormalBasis ℂ P
  calc
    _ ≤ ∑ x, ∑ i, ‖⟪label x, T (b i)⟫‖ ^ 2 := Finset.sum_le_sum fun x _ =>
      program_overlap_le_basis b T (p x) (hp x) (label x)
    _ = ∑ i, ∑ x, ‖⟪label x, T (b i)⟫‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _i : Fin (Module.finrank ℂ P), B := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [T.norm_map, b.orthonormal.norm_eq_one, one_pow, mul_one] using hl (T (b i))
    _ = _ := by simp [mul_comm]

/-- Jensen's inequality specialized to the positive-part quadratic. -/
theorem cost_of_mean [Nonempty X] (F : X → ℝ) :
    (Fintype.card X : ℝ) * (max 0 (2 * ((∑ x, F x) / Fintype.card X) - 1)) ^ 2 ≤
      ∑ x, (max 0 (2 * F x - 1)) ^ 2 := by
  let M : ℝ := Fintype.card X
  let c (x : X) := max 0 (2 * F x - 1)
  let q := max 0 (2 * ((∑ x, F x) / M) - 1)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 0 ≤ q := le_max_left _ _
  have hsum : M * q ≤ ∑ x, c x := by
    dsimp only [q]
    rw [mul_max_of_nonneg _ _ hM.le, mul_zero]
    refine max_le (Finset.sum_nonneg fun _ _ => le_max_left _ _) ?_
    calc
      _ = ∑ x, (2 * F x - 1) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
        change M * (2 * ((∑ x, F x) / M) - 1) = 2 * (∑ x, F x) - M
        field_simp
      _ ≤ _ := Finset.sum_le_sum fun _ _ => le_max_right _ _
  apply (mul_le_mul_iff_right₀ hM).mp
  calc
    _ = (M * q) ^ 2 := by rw [mul_pow, sq M, mul_assoc]
    _ ≤ (∑ x, c x) ^ 2 := pow_le_pow_left₀ (mul_nonneg hM.le hq) hsum _
    _ ≤ M * ∑ x, c x ^ 2 := by
      simpa [M] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : X => (1 : ℝ)) c

section Probe
variable (p : X → P) (hp : ∀ x, ‖p x‖ = 1) (V : P →ₗᵢ[ℂ] H)
    (A : H →ₗᵢ[ℂ] H) (R : X → H →ₗᵢ[ℂ] H)
    (K : X → Submodule ℂ H) [∀ x, (K x).HasOrthogonalProjection]
    (hinter : ∀ x, ∀ u ∈ K x, R x u = A u)
include hp hinter

/-- A uniform upper frame bound B permits nonorthogonal return labels.
The test is a single isometry on the full program space. -/
theorem sum_cost_of_bessel {B : ℝ}
    (hl : ∀ u : H, ∑ x, ‖⟪R x (V (p x)), u⟫‖ ^ 2 ≤ B * ‖u‖ ^ 2) :
    ∑ x, (max 0 (2 * ‖(K x).starProjection (V (p x))‖ ^ 2 - 1)) ^ 2 ≤
      B * (Module.finrank ℂ P : ℝ) := by
  refine le_trans ?_ (program_capacity p hp (A.comp V) (fun x => R x (V (p x))) hl)
  refine Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (le_max_left _ _) ?_ _
  exact probe_amplitude A (R x) (K x) (hinter x) (V (p x)) (by rw [V.norm_map, hp])

/-- The individual loss bound before averaging. -/
theorem sum_cost (hlabels : Orthonormal ℂ (fun x => R x (V (p x)))) :
    ∑ x, (max 0 (2 * ‖(K x).starProjection (V (p x))‖ ^ 2 - 1)) ^ 2 ≤
      (Module.finrank ℂ P : ℝ) := by
  rw [← one_mul (Module.finrank ℂ P : ℝ)]
  apply sum_cost_of_bessel p hp V A R K hinter
  intro u
  rw [one_mul]
  exact hlabels.sum_inner_products_le u

/-- C12's dimension bound for equiprobable alternatives. The average is
the mean joint fidelity over the actual label set `X`. -/
theorem program_cost [Nonempty X] (hlabels : Orthonormal ℂ (fun x => R x (V (p x)))) :
    (Fintype.card X : ℝ) *
      (max 0 (2 * ((∑ x, ‖(K x).starProjection (V (p x))‖ ^ 2) / Fintype.card X) - 1)) ^ 2 ≤
      (Module.finrank ℂ P : ℝ) :=
  (cost_of_mean (fun x => ‖(K x).starProjection (V (p x))‖ ^ 2)).trans
    (sum_cost p hp V A R K hinter hlabels)

end Probe

/-- A nonuniform prior has the weaker effective count `1 / ∑ x, w x ^ 2`.
This also applies to any upper frame bound after substituting `d = B * dim P`. -/
theorem weighted_cost_of_sum (w F : X → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1)
    {d : ℝ} (hsum : ∑ x, (max 0 (2 * F x - 1)) ^ 2 ≤ d) :
    (max 0 (2 * (∑ x, w x * F x) - 1)) ^ 2 ≤ (∑ x, w x ^ 2) * d := by
  let c (x : X) := max 0 (2 * F x - 1)
  have h : max 0 (2 * (∑ x, w x * F x) - 1) ≤ ∑ x, w x * c x := by
    refine max_le (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (le_max_left _ _)) ?_
    calc
      _ = ∑ x, w x * (2 * F x - 1) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ht, Finset.mul_sum]
        simp only [mul_left_comm (2 : ℝ)]
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw x)
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ w c).trans
      (mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- Solving the averaged dimension inequality for the mean fidelity. -/
theorem fidelity_ceiling {M d F : ℝ} (hM : 0 < M)
    (h : M * (max 0 (2 * F - 1)) ^ 2 ≤ d) :
    F ≤ (1 + Real.sqrt (d / M)) / 2 := by
  have hsq : (max 0 (2 * F - 1)) ^ 2 ≤ d / M :=
    (le_div_iff₀ hM).mpr (by rwa [mul_comm])
  have hu := (le_max_right _ _).trans (Real.le_sqrt_of_sq_le hsq)
  linarith only [hu]

/-- For 1024 equally likely orders and a two-dimensional program, the
four-place decimal in §25 is a strict upper bound. -/
theorem ten_decisions {F : ℝ} (h : 1024 * (max 0 (2 * F - 1)) ^ 2 ≤ 2) :
    F < 0.5221 := by
  have h' := fidelity_ceiling (by norm_num) h
  have up : Real.sqrt (2 / 1024) ≤ 0.044195 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith only [h', up]

section Perfect
omit [Fintype X] [FiniteDimensional ℂ P]
variable (p : X → P) (hp : ∀ x, ‖p x‖ = 1) (V : P →ₗᵢ[ℂ] H)
    (A : H →ₗᵢ[ℂ] H) (R : X → H →ₗᵢ[ℂ] H)
    (K : X → Submodule ℂ H) [∀ x, (K x).HasOrthogonalProjection]
    (hinter : ∀ x, ∀ u ∈ K x, R x u = A u)
include hp hinter

/-- Exact service forces the programs themselves to be orthogonal. -/
theorem perfect_programs_orthonormal
    (hlabels : Orthonormal ℂ (fun x => R x (V (p x))))
    (hperfect : ∀ x, ‖(K x).starProjection (V (p x))‖ ^ 2 = 1) :
    Orthonormal ℂ p := by
  have agree : ∀ x, R x (V (p x)) = A (V (p x)) := by
    intro x
    apply hinter
    rw [(K x).mem_iff_norm_starProjection, V.norm_map, hp]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hperfect, one_pow])
  refine ⟨hp, fun x y hxy => ?_⟩
  have h : ⟪R x (V (p x)), R y (V (p y))⟫ = 0 := hlabels.2 hxy
  rwa [agree, agree, A.inner_map_map, V.inner_map_map] at h

end Perfect

section Ensemble
variable {I : Type*} [Fintype I] [Nonempty I]

omit [Fintype X] in
/-- Choose a pure component at least as good as the mixture, independently
for each order. No uniformity of the component weights is needed. -/
theorem choose_component (w f : X → I → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (ht : ∀ x, ∑ i, w x i = 1) :
    ∃ k : X → I, ∀ x, ∑ i, w x i * f x i ≤ f x (k x) := by
  have good (x : X) : ∃ j, ∑ i, w x i * f x i ≤ f x j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image _ (f x) Finset.univ_nonempty
    refine ⟨j, ?_⟩
    calc
      _ ≤ ∑ i, w x i * f x j := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hj i hi) (hw x i)
      _ = _ := by rw [← Finset.sum_mul, ht, one_mul]
  exact ⟨fun x => (good x).choose, fun x => (good x).choose_spec⟩

variable (p : X → I → P) (hp : ∀ x i, ‖p x i‖ = 1)
    (w : X → I → ℝ) (hw : ∀ x i, 0 ≤ w x i) (ht : ∀ x, ∑ i, w x i = 1)
    (V : P →ₗᵢ[ℂ] H) (A : H →ₗᵢ[ℂ] H) (R : X → H →ₗᵢ[ℂ] H)
    (K : X → Submodule ℂ H) [∀ x, (K x).HasOrthogonalProjection]
    (hinter : ∀ x, ∀ u ∈ K x, R x u = A u)
    (hlabels : ∀ x y, x ≠ y → ∀ i j, ⟪R x (V (p x i)), R y (V (p y j))⟫ = 0)
include hp hw ht hinter hlabels

/-- The fidelity of a finite ensemble is the weighted average of the
component fidelities. Only labels belonging to distinct orders must be
orthogonal. There is no restriction on overlaps within an ensemble. -/
theorem sum_cost_ensemble :
    ∑ x, (max 0 (2 * (∑ i, w x i * ‖(K x).starProjection (V (p x i))‖ ^ 2) - 1)) ^ 2 ≤
      (Module.finrank ℂ P : ℝ) := by
  obtain ⟨k, hk⟩ := choose_component w
    (fun x i => ‖(K x).starProjection (V (p x i))‖ ^ 2) hw ht
  have labels : Orthonormal ℂ (fun x => R x (V (p x (k x)))) :=
    ⟨fun x => by rw [(R x).norm_map, V.norm_map, hp],
     fun x y hxy => hlabels x y hxy _ _⟩
  refine le_trans ?_ (sum_cost (fun x => p x (k x)) (fun x => hp x _) V A R K hinter labels)
  refine Finset.sum_le_sum fun x _ =>
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl ?_) _
  exact sub_le_sub (mul_le_mul_of_nonneg_left (hk x) zero_le_two) le_rfl

/-- The C12 bound with a separate finite mixture of programs for each
equiprobable order. -/
theorem program_cost_ensemble [Nonempty X] :
    (Fintype.card X : ℝ) *
      (max 0 (2 * ((∑ x, ∑ i, w x i * ‖(K x).starProjection (V (p x i))‖ ^ 2) /
        Fintype.card X) - 1)) ^ 2 ≤ (Module.finrank ℂ P : ℝ) :=
  (cost_of_mean (fun x => ∑ i, w x i * ‖(K x).starProjection (V (p x i))‖ ^ 2)).trans
    (sum_cost_ensemble p hp w hw ht V A R K hinter hlabels)

end Ensemble
end Distinctions.Recursion.C12
