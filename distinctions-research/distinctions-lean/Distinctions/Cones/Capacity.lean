module

public import Distinctions.Cones.Records
public import Distinctions.Cones.Allocation

@[expose] public section

/-!
# Existence of the best target and optimal measured chains

Represent each density as Xᴴ X with X in the compact set of matrices
of squared Frobenius norm one. This also covers singular targets.
-/

noncomputable section
namespace Distinctions.Cones.Cut
open Matrix FiniteMatrixQuantum Physics
open scoped ComplexOrder

section Compact
attribute [local instance] Matrix.normedAddCommGroup

private theorem normalized_compact :
    IsCompact {X : Qubit | (Xᴴ * X).trace = 1} := by
  letI : ProperSpace Qubit := inferInstanceAs (ProperSpace (Fin 2 → Fin 2 → ℂ))
  apply (isCompact_closedBall (0:Qubit) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  intro X hx
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, Matrix.norm_le_iff zero_le_one]
  intro i j
  change (Xᴴ * X).trace = 1 at hx
  have hs : ∑ l, ∑ k, ‖X k l‖^2 = (1:ℝ) := by
    have hh := congrArg Complex.re hx
    simpa only [trace,diag_apply,mul_apply,conjTranspose_apply,Complex.star_def,
      mul_comm (starRingEnd ℂ _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.re_sum,Complex.ofReal_re,Complex.one_re] using hh
  have he : ‖X i j‖^2 ≤ (1:ℝ) := by
    rw [← hs]
    exact (Finset.single_le_sum (f := fun k => ‖X k j‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun l => ∑ k, ‖X k l‖^2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ j))
  nlinarith

theorem capacity_exists (A : Blocks) : ∃ r, IsGreatest (values A) r := by
  let f (X : Qubit) := coefficient A (Xᴴ * X)
  have ne : {X : Qubit | (Xᴴ * X).trace = 1}.Nonempty := by
    obtain ⟨X,hx⟩ := posSemidef_iff_eq_transpose_mul_self.mp zero_density.psd
    exact ⟨X, by change (Xᴴ * X).trace = 1; rw [← hx,zero_density.normalized]⟩
  have hf : Continuous f := by unfold f coefficient; fun_prop
  obtain ⟨X,hx,hm⟩ := normalized_compact.exists_isMaxOn ne hf.continuousOn
  refine ⟨f X, ⟨_,⟨posSemidef_conjTranspose_mul_self X,hx⟩,rfl⟩,?_⟩
  rintro _ ⟨σ,hs,rfl⟩
  obtain ⟨Y,hy⟩ := posSemidef_iff_eq_transpose_mul_self.mp hs.psd
  rw [hy]
  exact hm (show Y ∈ {Z : Qubit | (Zᴴ * Z).trace = 1} from by change (Yᴴ * Y).trace = 1; rw [← hy,hs.normalized])

end Compact


theorem capacity_interval {A : Blocks} (h : Lift A) {r : ℝ} (hr : IsGreatest (values A) r) :
    r ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨C,_,he⟩ := one_witness h hr.1
  exact ⟨hr.2 (half_mem h),he ▸ C.gap_le⟩

variable {h T : ℕ}

/-- Strongest links are left single. The weaker ones get the second use. -/
theorem measured_chain (A : Fin h → Blocks) (hA : ∀ i, Lift (A i)) (ht : h ≤ T) :
    ∃ (c : Fin h → ℝ) (s : Finset (Fin h)), (∀ i, IsGreatest (values (A i)) (c i)) ∧
      s.card = 2*h-T ∧ Strongest c s ∧
      IsGreatest (protocols A T) (∏ i ∈ s, c i) := by
  choose c hc using fun i => capacity_exists (A i)
  have hu (i) : c i ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨hl,hh⟩ := capacity_interval (hA i) (hc i)
    exact ⟨by linarith,hh⟩
  obtain ⟨s,hs,hbest⟩ := strongest_exists c (k := 2*h-T) (by omega)
  exact ⟨c,s,hc,hs,hbest,protocol_max hA hc (relay_heterogeneous hu hs hbest)⟩

/-- Worst-case measured transmission over all coherent AND lifts.
The same chain of involutions attains the infimum for all budgets. -/
theorem measured_profile (ht : h ≤ T) :
    IsLeast {r | ∃ A : Fin h → Blocks, (∀ i, Lift (A i)) ∧ IsGreatest (protocols A T) r}
      ((1/2:ℝ)^(2*h-T)) := by
  refine ⟨⟨fun _ => backwards directional,fun _ => reverse_lift directional_lift,
    (directional_records ht).2⟩, ?_⟩
  rintro r ⟨A,hA,hr⟩
  obtain ⟨c,s,hc,hs,_,hm⟩ := measured_chain A hA ht
  rw [hr.unique hm, ← hs, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by norm_num)
    (fun i _ => (capacity_interval (hA i) (hc i)).1)

end Distinctions.Cones.Cut
