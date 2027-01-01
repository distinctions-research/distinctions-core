module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# A finite age record from a fixed terminal test

Fix a class and pull the successful terminal outputs back to a subspace
`L` of the apparatus. Suppose the positive powers through age `N` all
pass, while the launch vector fails the same test with positive weight.
Each state then has a component outside the span of all strictly later
states. Normalizing those components gives a single orthonormal readout.

The argument works for a linear isometry, including the forward action
of a unitary. Only the later spans need projections. Neither completeness
nor finite dimension of the apparatus is needed for the readout.
-/

namespace Distinctions.Observer.AgeRecord

open scoped InnerProductSpace

noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

section Reverse

variable {I : Type*} [LinearOrder I]
variable (𝕜) (v : I → E)

/-- The span used at one step of reverse Gram–Schmidt. -/
def later (i : I) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (v '' Set.Ioi i)

/-- A dependence would express its first nonzero term using later terms. -/
theorem linearIndependent_of_notMem_later (h : ∀ i, v i ∉ later 𝕜 v i) :
    LinearIndependent 𝕜 v := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hs i hi
  by_contra hci
  obtain ⟨j, hj, hmin⟩ := (s.filter fun k => c k ≠ 0).exists_min_image id
    ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨hj, hcj⟩ := Finset.mem_filter.mp hj
  apply h j
  apply ((later 𝕜 v j).smul_mem_iff hcj).mp
  rw [← Finset.add_sum_erase _ _ hj, add_eq_zero_iff_eq_neg] at hs
  rw [hs]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro k hk
  by_cases hck : c k = 0
  · rw [hck, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨hne, hks⟩ := Finset.mem_erase.mp hk
  have hjk : j ≤ k := hmin k (Finset.mem_filter.mpr ⟨hks, hck⟩)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, lt_of_le_of_ne hjk hne.symm, rfl⟩)

theorem later_antitone : Antitone (later 𝕜 v) := by
  intro i j hij
  exact Submodule.span_mono (Set.image_mono (Set.Ioi_subset_Ioi hij))

variable [Finite I]

instance later_finiteDimensional (i : I) : FiniteDimensional 𝕜 (later 𝕜 v i) :=
  FiniteDimensional.span_of_finite 𝕜 ((Set.Ioi i).toFinite.image v)

/-- The part of the current state orthogonal to every later state. -/
def residual (i : I) : E :=
  v i - ((later 𝕜 v i).orthogonalProjection (v i) : E)

/-- The candidate direction for the outcome reporting age `i`. -/
def tag (i : I) : E :=
  (‖residual 𝕜 v i‖ : 𝕜)⁻¹ • residual 𝕜 v i

theorem tag_mem_later {i j : I} (h : i < j) : tag 𝕜 v j ∈ later 𝕜 v i := by
  apply Submodule.smul_mem
  apply Submodule.sub_mem
  · exact Submodule.subset_span ⟨j, h, rfl⟩
  · exact later_antitone 𝕜 v h.le (Submodule.coe_mem _)

theorem tag_inner_eq_zero (i : I) {y : E} (hy : y ∈ later 𝕜 v i) :
    ⟪tag 𝕜 v i, y⟫_𝕜 = 0 := by
  rw [tag, inner_smul_left, residual, Submodule.orthogonalProjection_inner_eq_zero _ _ hy,
    mul_zero]

theorem tag_orthonormal (h : ∀ i, residual 𝕜 v i ≠ 0) : Orthonormal 𝕜 (tag 𝕜 v) := by
  constructor
  · intro i
    rw [tag, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h i))]
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact tag_inner_eq_zero 𝕜 v i (tag_mem_later 𝕜 v hlt)
    · exact inner_eq_zero_symm.mp (tag_inner_eq_zero 𝕜 v j (tag_mem_later 𝕜 v hgt))

/-- The overlap with the current state is exactly the residual length. -/
theorem tag_overlap (i : I) : ‖⟪tag 𝕜 v i, v i⟫_𝕜‖ = ‖residual 𝕜 v i‖ := by
  have h : ⟪residual 𝕜 v i, v i⟫_𝕜 = ⟪residual 𝕜 v i, residual 𝕜 v i⟫_𝕜 := by
    rw [residual, inner_sub_right, Submodule.orthogonalProjection_inner_eq_zero _ _
      (Submodule.coe_mem _), sub_zero]
  rw [tag, inner_smul_left, h, inner_self_eq_norm_sq_to_K, norm_mul, RCLike.norm_conj,
    norm_inv, norm_pow, RCLike.norm_ofReal, abs_norm, sq, ← mul_assoc]
  by_cases hz : ‖residual 𝕜 v i‖ = 0
  · simp [hz]
  · rw [inv_mul_cancel₀ hz, one_mul]

end Reverse

/-- The failure weight of running the terminal test already at launch. -/
def virtualFailure (L : Submodule 𝕜 E) (x : E) : ℝ :=
  Metric.infDist x (L : Set E) ^ 2

theorem virtualFailure_eq (L : Submodule 𝕜 E) [L.HasOrthogonalProjection] (x : E) :
    virtualFailure L x = ‖x - (L.orthogonalProjection x : E)‖ ^ 2 := by
  simp only [virtualFailure, Metric.infDist_eq_iInf, Submodule.orthogonalProjection_minimal,
    dist_eq_norm]
  rfl

variable {N : ℕ} {A : E →ₗᵢ[𝕜] E} {x : E} {L : Submodule 𝕜 E}

/-- The launch is indexed by zero. The terminal ages are indexed by
`Fin.succ`, so that the final age is included. -/
def orbit (A : E →ₗᵢ[𝕜] E) (x : E) (i : Fin (N + 1)) : E := (A ^ i.val) x

/-- One fixed subspace accepts all allowed positive ages. -/
def Passes (A : E →ₗᵢ[𝕜] E) (x : E) (L : Submodule 𝕜 E) (N : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ N → (A ^ k) x ∈ L

/-- The span of the first `N` positive powers, trivial at horizon zero. -/
def positiveSpan (A : E →ₗᵢ[𝕜] E) (x : E) (N : ℕ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun k : Fin N => (A ^ (k.val + 1)) x)

instance positiveSpan_finiteDimensional (A : E →ₗᵢ[𝕜] E) (x : E) (N : ℕ) :
    FiniteDimensional 𝕜 (positiveSpan A x N) :=
  FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)

theorem positiveSpan_le (h : Passes A x L N) {m : ℕ} (hm : m ≤ N) :
    positiveSpan A x m ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact h (k.val + 1) (by omega) (by omega)

/-- At age `i`, the later span is the image of the positive span
for the remaining horizon under the current power. -/
theorem later_eq_map (A : E →ₗᵢ[𝕜] E) (x : E) (i : Fin (N + 1)) :
    later 𝕜 (orbit A x) i = (positiveSpan A x (N - i.val)).map (A ^ i.val).toLinearMap := by
  rw [later, positiveSpan, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨j, hj, rfl⟩
    change i < j at hj
    let k : Fin (N - i.val) := ⟨j.val - i.val - 1, by omega⟩
    refine ⟨_, ⟨k, rfl⟩, ?_⟩
    change (A ^ i.val * A ^ (k.val + 1)) x = (A ^ j.val) x
    have hk : i.val + (k.val + 1) = j.val := by
      dsimp [k]
      omega
    rw [← pow_add, hk]
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    let j : Fin (N + 1) := ⟨i.val + (k.val + 1), by omega⟩
    refine ⟨j, show i.val < i.val + (k.val + 1) by omega, ?_⟩
    change (A ^ (i.val + (k.val + 1))) x = (A ^ i.val * A ^ (k.val + 1)) x
    rw [pow_add]

theorem later_le_map (h : Passes A x L N) (i : Fin (N + 1)) :
    later 𝕜 (orbit A x) i ≤ L.map (A ^ i.val).toLinearMap := by
  rw [later_eq_map]
  exact Submodule.map_mono (positiveSpan_le h (Nat.sub_le _ _))

/-- Exact finite-horizon distance formula, also valid at the last age. -/
theorem residual_sq_eq (A : E →ₗᵢ[𝕜] E) (x : E) (i : Fin (N + 1)) :
    ‖residual 𝕜 (orbit A x) i‖ ^ 2 =
      Metric.infDist x (positiveSpan A x (N - i.val) : Set E) ^ 2 := by
  rw [residual, ← virtualFailure_eq, virtualFailure, later_eq_map]
  exact congrArg (fun t : ℝ => t ^ 2) (Metric.infDist_image (A ^ i.val).isometry)

/-- The current state cannot itself be synthesized from later states. -/
theorem orbit_notMem_later (h : Passes A x L N) (hx : x ∉ L) (i : Fin (N + 1)) :
    orbit A x i ∉ later 𝕜 (orbit A x) i := by
  intro hi
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp (later_le_map h i hi)
  have hyx : y = x := (A ^ i.val).injective he
  exact hx (hyx ▸ hy)

/-- Even for a nonclosed good subspace, excluding the launch forces
linear independence of the entire orbit segment. -/
theorem orbit_linearIndependent (h : Passes A x L N) (hx : x ∉ L) :
    LinearIndependent 𝕜 (orbit (N := N) A x) :=
  linearIndependent_of_notMem_later 𝕜 _ (orbit_notMem_later h hx)

/-- Projecting onto the later span cannot bring the squared distance
below the failure weight of the virtual test. -/
theorem residual_bound (h : Passes A x L N) (i : Fin (N + 1)) :
    virtualFailure L x ≤ ‖residual 𝕜 (orbit A x) i‖ ^ 2 := by
  rw [residual_sq_eq, virtualFailure]
  apply (sq_le_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).mpr
  exact Metric.infDist_le_infDist_of_subset (positiveSpan_le h (Nat.sub_le _ _))
    (Submodule.nonempty _)

theorem orbit_residual_ne_zero (h : Passes A x L N) (hx : x ∉ L) (i : Fin (N + 1)) :
    residual 𝕜 (orbit A x) i ≠ 0 := by
  intro hz
  exact orbit_notMem_later h hx i (Submodule.orthogonalProjection_eq_self_iff.mp
    (sub_eq_zero.mp hz).symm)

theorem notMem_of_failure (hx : 0 < virtualFailure L x) : x ∉ L := by
  intro hm
  rw [virtualFailure, Metric.infDist_zero_of_mem hm] at hx
  simp at hx

/-- Counting the virtual age as well as the `N` terminal ages forces
at least `N + 1` dimensions in a finite apparatus. -/
theorem dimension_bound [FiniteDimensional 𝕜 E] (h : Passes A x L N)
    (hx : 0 < virtualFailure L x) : N + 1 ≤ Module.finrank 𝕜 E := by
  simpa using (orbit_linearIndependent h (notMem_of_failure hx)).fintype_card_le_finrank

/-- The positive-age tags span exactly the terminal states. -/
theorem tag_span_eq (h : Passes A x L N) (hx : x ∉ L) :
    Submodule.span 𝕜 (Set.range (tag 𝕜 (orbit (N := N) A x) ∘ Fin.succ)) =
      positiveSpan A x N := by
  have ho := (tag_orthonormal 𝕜 (orbit A x) (orbit_residual_ne_zero h hx)).comp
    Fin.succ (Fin.succ_injective N)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := tag_mem_later 𝕜 (orbit A x) (Fin.succ_pos i)
    rw [later_eq_map, Fin.val_zero, Nat.sub_zero, pow_zero] at hi
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hi
    change y = _ at he
    rw [he] at hy
    exact hy
  · rw [finrank_span_eq_card ho.linearIndependent]
    exact finrank_range_le_card (R := 𝕜) (fun k : Fin N => (A ^ (k.val + 1)) x)

/-- Parseval on the finite span suffices for a complete probability law. -/
theorem sum_overlap_sq {u : Fin N → E} (hu : Orthonormal 𝕜 u)
    (hy : x ∈ Submodule.span 𝕜 (Set.range u)) :
    ∑ j, ‖⟪u j, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hy
  apply @RCLike.ofReal_injective 𝕜 _
  simp only [hu.inner_right_fintype, RCLike.ofReal_sum, RCLike.ofReal_pow,
    ← inner_self_eq_norm_sq_to_K, hu.inner_sum, RCLike.conj_mul]

/-- For a unit launch vector these squared overlaps are the probabilities
of the correct outcomes. The same family works for every terminal age.
An outcome has zero probability on strictly later states. The total
weight at every terminal age equals the squared launch norm. -/
theorem age_readout (h : Passes A x L N) (hx : 0 < virtualFailure L x) :
    ∃ u : Fin N → E, Orthonormal 𝕜 u ∧
      (∀ i, virtualFailure L x ≤ ‖⟪u i, (A ^ (i.val + 1)) x⟫_𝕜‖ ^ 2) ∧
      (∀ i j, i < j → ⟪u i, (A ^ (j.val + 1)) x⟫_𝕜 = 0) ∧
      (∀ i : Fin N, ∑ j, ‖⟪u j, (A ^ (i.val + 1)) x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2) := by
  have ho := tag_orthonormal 𝕜 (orbit A x) (orbit_residual_ne_zero h (notMem_of_failure hx))
  have hu := ho.comp Fin.succ (Fin.succ_injective N)
  refine ⟨_, hu, ?_, ?_, ?_⟩
  · intro i
    change virtualFailure L x ≤ ‖⟪tag 𝕜 (orbit A x) i.succ, orbit A x i.succ⟫_𝕜‖ ^ 2
    rw [tag_overlap]
    exact residual_bound h i.succ
  · intro i j hij
    exact tag_inner_eq_zero 𝕜 (orbit A x) i.succ
      (Submodule.subset_span ⟨j.succ, Fin.succ_lt_succ_iff.mpr hij, rfl⟩)
  · intro i
    rw [sum_overlap_sq hu, LinearIsometry.norm_map]
    rw [tag_span_eq h (notMem_of_failure hx)]
    exact Submodule.subset_span ⟨i, rfl⟩

end

end Distinctions.Observer.AgeRecord
