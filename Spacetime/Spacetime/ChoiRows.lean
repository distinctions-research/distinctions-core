module

public import Spacetime.ProgramCost
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# C12. A processor acting only on the work and the program

`S` is the reference, `W` is the work, `P` is the program and `E` is the
retained environment. The dilation never acts on the reference. We
derive the output label Gram entries from the reference probe states
and program overlaps, and lift agreement on a target vector to its full
environment subspace.
-/

@[expose] public section
noncomputable section
namespace Distinctions.Recursion.C12
open scoped ComplexInnerProductSpace TensorProduct
open TensorProduct

variable {S W P E : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Attach the fixed normalized work-reference state before processing. -/
def attach (Ω : S ⊗[ℂ] W) (hΩ : ‖Ω‖ = 1) :
    P →ₗᵢ[ℂ] S ⊗[ℂ] W ⊗[ℂ] P where
  toLinearMap := TensorProduct.mk ℂ _ _ Ω
  norm_map' p := by change ‖Ω ⊗ₜ[ℂ] p‖ = ‖p‖; rw [norm_tmul, hΩ, one_mul]

/-- Keep the reference untouched while the processor consumes the program. -/
def withReference (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] E) :
    S ⊗[ℂ] W ⊗[ℂ] P →ₗᵢ[ℂ] S ⊗[ℂ] (W ⊗[ℂ] E) :=
  (D.lTensor S).comp (assocIsometry ℂ S W P).toLinearIsometry

def prepared (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] E) (Ω : S ⊗[ℂ] W) (hΩ : ‖Ω‖ = 1) :
    P →ₗᵢ[ℂ] S ⊗[ℂ] (W ⊗[ℂ] E) :=
  (withReference S D).comp (attach Ω hΩ)

/-- A reference action can be moved through the dilation. -/
theorem commute_reference (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] E) (r : S →ₗᵢ[ℂ] S)
    (Ω : S ⊗[ℂ] W) (p : P) :
    r.rTensor (W ⊗[ℂ] E) (withReference S D (Ω ⊗ₜ[ℂ] p)) =
      withReference S D ((r.rTensor W Ω) ⊗ₜ[ℂ] p) := by
  induction Ω using TensorProduct.inductionOn with
  | tmul s w => simp [withReference]
  | add x y hx hy => rw [add_tmul, map_add, map_add, map_add, add_tmul, map_add, hx, hy]

/-- The Gram entries factor exactly, including for nonorthogonal labels. -/
theorem return_gram (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] E) (Ω : S ⊗[ℂ] W) (hΩ : ‖Ω‖ = 1)
    (r s : S →ₗᵢ[ℂ] S) (p q : P) :
    ⟪r.rTensor (W ⊗[ℂ] E) (prepared D Ω hΩ p),
      s.rTensor (W ⊗[ℂ] E) (prepared D Ω hΩ q)⟫ =
    ⟪r.rTensor W Ω, s.rTensor W Ω⟫ * ⟪p, q⟫ := by
  change ⟪r.rTensor (W ⊗[ℂ] E) (withReference S D (Ω ⊗ₜ[ℂ] p)),
    s.rTensor (W ⊗[ℂ] E) (withReference S D (Ω ⊗ₜ[ℂ] q))⟫ = _
  rw [commute_reference, commute_reference]
  let a := (r.rTensor W Ω) ⊗ₜ[ℂ] p
  let b := (s.rTensor W Ω) ⊗ₜ[ℂ] q
  let f := TensorProduct.assoc ℂ S W P
  exact (TensorProduct.inner_map_map (.id : S →ₗᵢ[ℂ] S) D (f a) (f b)).trans
    (inner_assoc_assoc a b)

variable {X Z : Type*} [Fintype Z]

/-- Expansion on any orthonormal family, e.g. the simultaneous work and
flipped-reference computational basis vectors. The common factor `c`
allows for normalized Choi states. -/
theorem row_orthogonal (r : X → S →ₗᵢ[ℂ] S) (Ω : S ⊗[ℂ] W)
    (σ : X → Z → ℂ) (b : Z → S ⊗[ℂ] W) (hb : Orthonormal ℂ b) (c : ℂ)
    (hexp : ∀ x, (r x).rTensor W Ω = c • ∑ z, σ x z • b z)
    (hreal : ∀ x z, star (σ x z) = σ x z)
    (hrows : ∀ x y, x ≠ y → ∑ z, σ x z * σ y z = 0)
    (x y : X) (hxy : x ≠ y) : ⟪(r x).rTensor W Ω, (r y).rTensor W Ω⟫ = 0 := by
  rw [hexp, hexp, inner_smul_left, inner_smul_right, hb.inner_sum]
  simp only [starRingEnd_apply, hreal, hrows x y hxy, mul_zero]

theorem return_orthonormal (D : W ⊗[ℂ] P →ₗᵢ[ℂ] W ⊗[ℂ] E) (Ω : S ⊗[ℂ] W)
    (hΩ : ‖Ω‖ = 1) (r : X → S →ₗᵢ[ℂ] S) (p : X → P) (hp : ∀ x, ‖p x‖ = 1)
    (σ : X → Z → ℂ) (b : Z → S ⊗[ℂ] W) (hb : Orthonormal ℂ b) (c : ℂ)
    (hexp : ∀ x, (r x).rTensor W Ω = c • ∑ z, σ x z • b z)
    (hreal : ∀ x z, star (σ x z) = σ x z)
    (hrows : ∀ x y, x ≠ y → ∑ z, σ x z * σ y z = 0) :
    Orthonormal ℂ (fun x => (r x).rTensor (W ⊗[ℂ] E) (prepared D Ω hΩ (p x))) := by
  constructor
  · intro x
    rw [((r x).rTensor (W ⊗[ℂ] E)).norm_map, (prepared D Ω hΩ).norm_map, hp]
  · intro x y hxy
    rw [return_gram, row_orthogonal r Ω σ b hb c hexp hreal hrows x y hxy, zero_mul]

/-- All environment choices are allowed for the target vector. -/
def targetSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : S ⊗[ℂ] W) : Submodule ℂ (S ⊗[ℂ] (W ⊗[ℂ] E)) :=
  LinearMap.range ((TensorProduct.assoc ℂ S W E).toLinearMap.comp (TensorProduct.mk ℂ _ _ t))

theorem lift_target (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : W →ₗᵢ[ℂ] W) (r : S →ₗᵢ[ℂ] S) (t : S ⊗[ℂ] W)
    (h : r.rTensor W t = a.lTensor S t) (u : S ⊗[ℂ] (W ⊗[ℂ] E))
    (hu : u ∈ targetSpace E t) :
    r.rTensor (W ⊗[ℂ] E) u = (a.rTensor E).lTensor S u := by
  obtain ⟨e, rfl⟩ := LinearMap.mem_range.mp hu
  let f := TensorProduct.assoc ℂ S W E
  have left (v : S ⊗[ℂ] W) :
      r.rTensor (W ⊗[ℂ] E) (f (v ⊗ₜ[ℂ] e)) = f ((r.rTensor W v) ⊗ₜ[ℂ] e) := by
    induction v using TensorProduct.inductionOn with
    | tmul s w => simp [f]
    | add x y hx hy => rw [add_tmul, map_add, map_add, map_add, add_tmul, map_add, hx, hy]
  have right (v : S ⊗[ℂ] W) :
      (a.rTensor E).lTensor S (f (v ⊗ₜ[ℂ] e)) = f ((a.lTensor S v) ⊗ₜ[ℂ] e) := by
    induction v using TensorProduct.inductionOn with
    | tmul s w => simp [f]
    | add x y hx hy => rw [add_tmul, map_add, map_add, map_add, add_tmul, map_add, hx, hy]
  exact (left t).trans (by rw [h]; exact (right t).symm)

/-- A simultaneous reference permutation and a sign on its basis vectors
give the row expansion used above. The work labels keep the columns
orthogonal even if only normalization of the permuted vectors is known. -/
theorem signed_rows (r : X → S →ₗᵢ[ℂ] S) (σ : X → Z → ℂ)
    (e u : Z → S) (w : Z → W) (hu : ∀ z, ‖u z‖ = 1) (hw : Orthonormal ℂ w)
    (hr : ∀ x z, r x (e z) = σ x z • u z) (c : ℂ) :
    Orthonormal ℂ (fun z => u z ⊗ₜ[ℂ] w z) ∧
    ∀ x, (r x).rTensor W (c • ∑ z, e z ⊗ₜ[ℂ] w z) =
      c • ∑ z, σ x z • (u z ⊗ₜ[ℂ] w z) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z
    rw [norm_tmul, hu, hw.norm_eq_one, one_mul]
  · intro i j hij
    rw [inner_tmul, hw.2 hij, mul_zero]
  · intro x
    rw [map_smul, map_sum]
    simp [hr, smul_tmul']

end Distinctions.Recursion.C12
