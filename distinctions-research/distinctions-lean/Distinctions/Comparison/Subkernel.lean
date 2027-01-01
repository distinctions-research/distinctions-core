module

public import Distinctions.Comparison.Dimension

@[expose] public section

/-!
# Representing a positive subkernel on the finite cyclic space

A kernel lying between zero and the full Gram kernel in positive
semidefinite order vanishes on the same null combinations as the full
kernel. Its columns therefore descend to functionals on the cyclic
space. Finite dimension identifies those functionals with vectors.
-/

noncomputable section
namespace Distinctions.Comparison
open Cyclic Finset

variable {G : Type} [Group G] {f : G → ℝ}

namespace Subkernel

/-- Positive semidefiniteness on arbitrary finite lists of labels. -/
def PSD (k : G → G → ℝ) :=
  ∀ (ι : Type) [Fintype ι] (g : ι → G), Positive (fun i j => k (g i) (g j))

omit [Group G] in
theorem PSD.symm {k : G → G → ℝ} (hk : PSD k) (i j : G) : k i j = k j i :=
  (hk (Fin 2) ![i,j]).symm 0 1

theorem diagonal (h₁ : f 1 = 1) {k : G → G → ℝ}
    (hle : PSD (fun i j => f (i⁻¹*j) - k i j)) (z : G) : k z z ≤ 1 := by
  have ht := (hle Unit (fun _ => z)).test (fun _ => 1)
  simpa [h₁,sub_nonneg] using ht

/-- A zero linear combination gives zero quadratic form for the full
kernel, hence a nonpositive quadratic form for the dominated kernel. -/
private theorem nonpos {k : G → G → ℝ}
    (hle : PSD (fun i j => f (i⁻¹*j) - k i j))
    {ι : Type} [Fintype ι] (g : ι → G) (a : ι → ℝ)
    (hz : ∑ i, a i • v f (g i) = 0) :
    (∑ i, ∑ j, a i * a j * k (g i) (g j)) ≤ 0 := by
  have hfull (i : ι) : (∑ j, a i * a j * f ((g i)⁻¹ * g j)) = 0 := by
    have h := congrArg (eval f (g i)) hz
    rw [map_sum,map_zero] at h
    simp only [map_smul,smul_eq_mul] at h
    simp only [mul_assoc,← Finset.mul_sum]
    exact mul_eq_zero_of_right _ h
  have ht := (hle ι g).test a
  simp only [mul_sub,sum_sub_distrib,hfull,sum_const_zero,zero_sub,sum_neg_distrib,neg_nonneg] at ht
  exact ht

/-- Augment the original list by a single test label. Choosing the new
coefficient as minus the cross term forces that cross term to vanish. -/
theorem null (h₁ : f 1 = 1) {k : G → G → ℝ} (hk : PSD k)
    (hle : PSD (fun i j => f (i⁻¹*j) - k i j))
    {ι : Type} [Fintype ι] (g : ι → G) (a : ι → ℝ)
    (hz : ∑ i, a i • v f (g i) = 0) (z : G) :
    (∑ i, a i * k z (g i)) = 0 := by
  let t := ∑ i, a i * k z (g i)
  let g' : Option ι → G := fun i => i.elim z g
  let a' : Option ι → ℝ := fun i => i.elim (-t) a
  have hp := (hk (Option ι) g').test a'
  simp only [Fintype.sum_option,g',a',Option.elim,sum_add_distrib] at hp
  have hleft : (∑ i, -t * a i * k z (g i)) = -t*t := by
    simp only [mul_assoc,← Finset.mul_sum]
    rfl
  have hright : (∑ i, a i * -t * k (g i) z) = -t*t := by
    rw [← hleft]
    exact sum_congr rfl fun i _ => by rw [hk.symm (g i) z,mul_comm (a i) (-t)]
  rw [hleft,hright] at hp
  change t = 0
  have hdiag := mul_le_mul_of_nonneg_left (diagonal h₁ hle z) (sq_nonneg t)
  nlinarith only [hp,hdiag,nonpos hle g a hz,sq_nonneg t]

/-- A linear choice of finite expansions in the cyclic generators. -/
private theorem section_exists (f : G → ℝ) :
    ∃ S : space f →ₗ[ℝ] (G →₀ ℝ),
      ∀ x, Finsupp.linearCombination ℝ (v f) (S x) = x := by
  let T := Finsupp.linearCombination ℝ (v f)
  have hs : Function.Surjective T := by
    intro x
    obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp x.property
    refine ⟨a,Subtype.ext ?_⟩
    rw [show T = Finsupp.linearCombination ℝ (v f) from rfl,
      Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum]
    exact ha
  obtain ⟨S,hS⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  exact ⟨S,fun x => LinearMap.congr_fun hS x⟩

theorem descends (h₁ : f 1 = 1) {k : G → G → ℝ} (hk : PSD k)
    (hle : PSD (fun i j => f (i⁻¹*j) - k i j)) (z : G) (c : G →₀ ℝ)
    (hz : Finsupp.linearCombination ℝ (v f) c = 0) :
    Finsupp.linearCombination ℝ (k z) c = 0 := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum,
    sum_subtype c.support (p := fun x => x ∈ c.support) (fun _ => Iff.rfl)] at hz ⊢
  exact null h₁ hk hle (fun i : c.support => i.val) (fun i => c i) hz z

/-- The finite cyclic pairing identifies vectors with all linear
functionals. Injectivity follows by evaluating on the generators. -/
theorem represents (h : PositiveKernel f) [FiniteDimensional ℝ (space f)]
    (L : space f →ₗ[ℝ] ℝ) : ∃ y : space f, ∀ j, eval f j y = L (v f j) := by
  let J : space f →ₗ[ℝ] (space f →ₗ[ℝ] ℝ) := {
    toFun := row h
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      rw [symmetric h (x+y),map_add,LinearMap.add_apply,symmetric h z x,symmetric h z y]
    map_smul' := by
      intro r x
      apply LinearMap.ext
      intro y
      rw [symmetric h (r • x),map_smul,LinearMap.smul_apply,symmetric h y x]
      rfl }
  have inj : Function.Injective J := by
    intro x y he
    apply Subtype.ext
    funext j
    exact (row_v h x j).symm.trans ((LinearMap.congr_fun he (v f j)).trans (row_v h y j))
  have dim : Module.finrank ℝ (space f) = Module.finrank ℝ (space f →ₗ[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj L
  exact ⟨y,fun j => (row_v h y j).symm.trans (LinearMap.congr_fun hy (v f j))⟩

end Subkernel

/-- A positive kernel dominated by the response kernel is represented by
a linear operator on the very same finite-dimensional cyclic space. -/
theorem subkernel_operator {G : Type} [Group G] {f : G → ℝ}
    (h₁ : f 1 = 1) (h : PositiveKernel f) (hb : BddAbove (gramRanks f))
    (k : G → G → ℝ)
    (hk : ∀ (ι : Type) [Fintype ι] (g : ι → G), Positive (fun i j => k (g i) (g j)))
    (hle : ∀ (ι : Type) [Fintype ι] (g : ι → G),
      Positive (fun i j => f ((g i)⁻¹ * g j) - k (g i) (g j))) :
    ∃ B : Cyclic.space f →ₗ[ℝ] Cyclic.space f,
      ∀ i j, Cyclic.eval f i (B (Cyclic.v f j)) = k i j := by
  haveI := (h.finite_span_iff h₁).mpr hb
  obtain ⟨S,hS⟩ := Subkernel.section_exists f
  let L (i : G) := (Finsupp.linearCombination ℝ (k i)).comp S
  have hL (i j : G) : L i (v f j) = k i j := by
    have he : Finsupp.linearCombination ℝ (v f)
        (S (v f j) - Finsupp.single j 1) = 0 := by
      rw [map_sub,hS,Finsupp.linearCombination_single,one_smul,sub_self]
    have hz := Subkernel.descends h₁ hk hle i _ he
    rw [map_sub,Finsupp.linearCombination_single,one_smul,sub_eq_zero] at hz
    exact hz
  choose y hy using fun i => Subkernel.represents h (L i)
  have hy' (i j : G) := (hy i j).trans (hL i j)
  refine ⟨(Finsupp.linearCombination ℝ y).comp S,fun i j => ?_⟩
  refine Eq.trans ?_ (hL i j)
  simp only [L,LinearMap.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,
    map_smul,hy']
  exact sum_congr rfl fun z _ => congrArg ((S (v f j)) z • ·) (Subkernel.PSD.symm hk z i)

end Distinctions.Comparison
