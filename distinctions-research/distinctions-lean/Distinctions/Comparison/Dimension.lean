module

public import Distinctions.Comparison.Representation

@[expose] public section

/-!
# When Observers Compare, Theorem 1, the dimension assertion

An independent family of kernel columns stays independent when evaluated
just on its own labels. Consequently a bound on finite Gram ranks forces
a basis selected from the kernel columns to be finite. Its labels give
an attaining list and the cyclic representation realizes that dimension.
-/

noncomputable section
universe u
namespace Distinctions.Comparison
open Cyclic Module
open scoped RealInnerProductSpace

variable {G : Type u} [Group G] {f : G → ℝ}

/-- Finite lists include the empty list and may repeat labels. -/
def gramRanks (f : G → ℝ) : Set ℕ :=
  {d | ∃ (n : ℕ) (g : Fin n → G), (Matrix.of (kernel f g)).rank = d}

/-- Dimensions realized by finite orthogonal models of the response. -/
def modelDimensions (f : G → ℝ) : Set ℕ :=
  {d | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (u : V) (U : G →* (V ≃ₗᵢ[ℝ] V)),
    ‖u‖ = 1 ∧ (∀ x, f x = ⟪u,U x u⟫) ∧ finrank ℝ V = d}

/-- In an arbitrary finite orthogonal model, each column is the image of
a single orbit vector under the same linear readout map. -/
theorem rank_le_model {V ι : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (u : V) (U : G →* (V ≃ₗᵢ[ℝ] V))
    (hf : ∀ x, f x = ⟪u,U x u⟫) (g : ι → G) :
    (Matrix.of (kernel f g)).rank ≤ finrank ℝ V := by
  let read : V →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i =>
    (innerₛₗ ℝ u).comp (U (g i)⁻¹).toLinearEquiv.toLinearMap
  rw [Matrix.rank_eq_finrank_span_cols]
  apply le_trans _ (LinearMap.finrank_range_le read)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  refine ⟨U (g j) u,?_⟩
  funext i
  change ⟪u,U (g i)⁻¹ (U (g j) u)⟫ = f ((g i)⁻¹ * g j)
  rw [hf,map_mul]
  rfl

theorem rank_le_dimension {r d : ℕ} (hr : r ∈ gramRanks f) (hd : d ∈ modelDimensions f) :
    r ≤ d := by
  obtain ⟨n,g,rfl⟩ := hr
  obtain ⟨V,_,_,_,u,U,_,hf,rfl⟩ := hd
  exact rank_le_model u U hf g

/-- Any finite independent family of full response columns already
exhibits full rank on its principal Gram block. -/
theorem PositiveKernel.full_rank (h : PositiveKernel f) (h₁ : f 1 = 1)
    {ι : Type*} [Fintype ι] (g : ι → G) (hi : LinearIndependent ℝ (col f ∘ g)) :
    (Matrix.of (kernel f g)).rank = Fintype.card ι := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply finrank_span_eq_card
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let x := ∑ i, c i • v f (g i)
  have orth (j : ι) : eval f (g j) x = 0 := by
    have hz := congrFun hc j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Matrix.col_apply,
      Matrix.of_apply] at hz
    simp only [x,map_sum,map_smul]
    exact hz
  have hx : x = 0 := by
    apply definite h h₁
    change row h x (∑ i, c i • v f (g i)) = 0
    simp only [map_sum,map_smul,row_v,orth,smul_zero,Finset.sum_const_zero]
  apply Fintype.linearIndependent_iff.mp hi c
  have hz := congrArg Subtype.val hx
  unfold x at hz
  rw [Submodule.coe_sum] at hz
  exact hz

/-- Bounded Gram ranks give a finite spanning list of independent columns.
If a chosen basis were infinite, its first B+1 members would violate B. -/
theorem PositiveKernel.basis_list (h : PositiveKernel f) (h₁ : f 1 = 1)
    (hb : BddAbove (gramRanks f)) :
    ∃ (n : ℕ) (g : Fin n → G), Function.Injective g ∧
      Submodule.span ℝ (Set.range (col f ∘ g)) = space f ∧
      LinearIndependent ℝ (col f ∘ g) := by
  classical
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ (col f)
  haveI : Finite κ := by
    by_contra hi'
    haveI : Infinite κ := ⟨hi'⟩
    obtain ⟨B,hB⟩ := hb
    let e : Fin (B+1) → κ := (Infinite.natEmbedding κ) ∘ Fin.val
    have he : Function.Injective e := (Infinite.natEmbedding κ).injective.comp Fin.val_injective
    have hm : B+1 ∈ gramRanks f := by
      refine ⟨B+1,a ∘ e,?_⟩
      exact (h.full_rank h₁ _ (hi.comp e he)).trans (Fintype.card_fin _)
    exact Nat.not_succ_le_self B (hB hm)
  letI := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ,a ∘ e,ha.comp e.injective,?_,hi.comp e e.injective⟩
  have he : Set.range (col f ∘ (a ∘ e)) = Set.range (col f ∘ a) := by
    change Set.range ((col f ∘ a) ∘ e) = _
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
  rw [he]
  exact hs

/-- Retain the dimension of the specific cyclic witness in
`PositiveKernel.model`. Its existential conclusion alone does not
record which space realizes the model. -/
theorem PositiveKernel.cyclic_dimension (h : PositiveKernel f) (h₁ : f 1 = 1)
    [FiniteDimensional ℝ (space f)] : finrank ℝ (space f) ∈ modelDimensions f := by
  letI : InnerProductSpace.Core ℝ (space f) := core h h₁
  letI : NormedAddCommGroup (space f) := @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ _
  letI : InnerProductSpace ℝ (space f) := InnerProductSpace.ofCore (core h h₁)
  have hs (a : G) (x : space f) : ‖shift f a x‖ = ‖x‖ := by
    have he : ‖shift f a x‖^2 = ‖x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      exact invariant h a x x
    nlinarith [norm_nonneg (shift f a x),norm_nonneg x]
  let U : G →* (space f ≃ₗᵢ[ℝ] space f) := {
    toFun a := ⟨shift f a,hs a⟩
    map_one' := LinearIsometryEquiv.ext (act_one f)
    map_mul' := fun a b => LinearIsometryEquiv.ext (act_mul f a b) }
  refine ⟨space f,inferInstance,inferInstance,inferInstance,v f 1,U,?_,?_,rfl⟩
  · have he : ‖v f 1‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change row h (v f 1) (v f 1) = 1
      rw [row_v]
      change f ((1:G)⁻¹*1) = 1
      simp [h₁]
    nlinarith [norm_nonneg (v f 1)]
  · intro x
    change f x = row h (v f 1) (act f x (v f 1))
    rw [act_v,mul_one,symmetric,row_v]
    change f x = f ((1:G)⁻¹*x)
    simp

/-- A bound on all finite Gram ranks is equivalent to finite
dimensionality of the cyclic span of columns. -/
theorem PositiveKernel.finite_span_iff (h : PositiveKernel f) (h₁ : f 1 = 1) :
    FiniteDimensional ℝ (space f) ↔ BddAbove (gramRanks f) := by
  constructor
  · intro hf
    exact ⟨_,fun _ hr => rank_le_dimension hr (h.cyclic_dimension h₁)⟩
  · intro hb
    obtain ⟨n,g,_,hs,_⟩ := h.basis_list h₁ hb
    rw [← hs]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The finite-dimensional existence assertion of Theorem 1. -/
theorem PositiveKernel.finite_model_iff (h : PositiveKernel f) (h₁ : f 1 = 1) :
    (modelDimensions f).Nonempty ↔ BddAbove (gramRanks f) := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,fun _ hr => rank_le_dimension hr hd⟩
  · intro hb
    haveI := (h.finite_span_iff h₁).mpr hb
    exact ⟨_,h.cyclic_dimension h₁⟩

/-- The cyclic dimension is the largest Gram rank and the least
finite model dimension. A list of exactly that many distinct histories
already attains the largest rank. -/
theorem PositiveKernel.minimum_dimension (h : PositiveKernel f) (h₁ : f 1 = 1)
    (hb : BddAbove (gramRanks f)) :
    ∃ (d : ℕ) (g : Fin d → G), Function.Injective g ∧
      (Matrix.of (kernel f g)).rank = d ∧ d = finrank ℝ (space f) ∧
      IsGreatest (gramRanks f) d ∧ IsLeast (modelDimensions f) d := by
  obtain ⟨d,g,hg,hs,hi⟩ := h.basis_list h₁ hb
  haveI := (h.finite_span_iff h₁).mpr hb
  have hd : d = finrank ℝ (space f) := by
    rw [← hs,finrank_span_eq_card hi,Fintype.card_fin]
  have hr := (h.full_rank h₁ g hi).trans (Fintype.card_fin d)
  have hr' : d ∈ gramRanks f := ⟨d,g,hr⟩
  have hm : d ∈ modelDimensions f := hd.symm ▸ h.cyclic_dimension h₁
  exact ⟨d,g,hg,hr,hd,⟨hr',fun _ h' => rank_le_dimension h' hm⟩,
    ⟨hm,fun _ h' => rank_le_dimension hr' h'⟩⟩

/-- With an explicit ceiling B, a model of dimension at most B exists
exactly when all finite Gram ranks are at most B. -/
theorem PositiveKernel.model_at_most (h : PositiveKernel f) (h₁ : f 1 = 1) (B : ℕ) :
    (∃ d ∈ modelDimensions f, d ≤ B) ↔
      (∀ n (g : Fin n → G), (Matrix.of (kernel f g)).rank ≤ B) := by
  constructor
  · rintro ⟨d,hd,hB⟩ n g
    exact (rank_le_dimension (f := f) ⟨n,g,rfl⟩ hd).trans hB
  · intro hB
    have hb : BddAbove (gramRanks f) := by
      refine ⟨B,?_⟩
      rintro _ ⟨n,g,rfl⟩
      exact hB n g
    obtain ⟨d,g,_,hr,_,_,hm⟩ := h.minimum_dimension h₁ hb
    exact ⟨d,hm.1,hr ▸ hB d g⟩

/-- In the unbounded case every natural rank occurs, already on a
list of that many distinct controls. -/
theorem PositiveKernel.unbounded_lists (h : PositiveKernel f) (h₁ : f 1 = 1)
    (hb : ¬ BddAbove (gramRanks f)) (n : ℕ) :
    ∃ g : Fin n → G, Function.Injective g ∧ (Matrix.of (kernel f g)).rank = n := by
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ (col f)
  haveI : Infinite κ := by
    refine ⟨fun hκ => hb ((h.finite_span_iff h₁).mp ?_)⟩
    unfold space
    rw [← hs]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let e : Fin n → κ := (Infinite.natEmbedding κ) ∘ Fin.val
  have he : Function.Injective e := (Infinite.natEmbedding κ).injective.comp Fin.val_injective
  exact ⟨a ∘ e,ha.comp he,(h.full_rank h₁ _ (hi.comp e he)).trans (Fintype.card_fin _)⟩

/-- Direct form for an apparatus satisfying the scalar replacement law. -/
theorem Replacement.dimension_criterion {m : G} (h : Replacement f m) :
    (modelDimensions f).Nonempty ↔ BddAbove (gramRanks f) :=
  PositiveKernel.finite_model_iff (fun _ _ g => h.positive g) h.blank

end Distinctions.Comparison
