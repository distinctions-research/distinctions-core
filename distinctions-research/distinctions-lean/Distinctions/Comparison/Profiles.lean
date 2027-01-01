module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Replacement and finite spaces of operational profiles

*When Observers Compare*, §§2, 4–5. No topology or dimension restriction
on the group is part of the hypotheses. To use the sup norm we regard
the set of continuations as discrete in the construction.
-/

noncomputable section
universe u v w
namespace Distinctions.Comparison
open Module

variable {G : Type u} [Group G] {ι : Type v} {f : G → ℝ} {m : G}

/-- The observable scalar assumptions, including calibration and (R). -/
structure Replacement (f : G → ℝ) (m : G) : Prop where
  bounded : ∀ g, |f g| ≤ 1
  blank : f 1 = 1
  restart : ∀ g h, (f (g*h) + f (g*m*h))/2 = f g * f h

/-- The finite list may have repetitions. -/
def kernel (f : G → ℝ) (g : ι → G) (i j : ι) := f ((g i)⁻¹ * g j)

/-- Only the selected pulses need preserve the finite span. -/
structure Frame (f : G → ℝ) (g : ι → G) (W : Type w) [NormedAddCommGroup W]
    [NormedSpace ℝ W] where
  vector : ι → W
  coord : ι → W →ₗ[ℝ] ℝ
  pulse : ι → W →ₗ[ℝ] W
  unit : ∀ i, ‖vector i‖ ≤ 1
  bound : ∀ i x, |coord i x| ≤ ‖x‖
  entry : ∀ i j, coord i (vector j) = kernel f g i j
  calibrate : ∀ i, coord i (vector i) = 1
  reflects : ∀ i x, pulse i x = (2 * coord i x) • vector i - x
  invol : ∀ i, Function.Involutive (pulse i)
  isometry : ∀ i x, ‖pulse i x‖ = ‖x‖

section Reflection
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : V →ₗ[ℝ] ℝ) (v : V)

/-- Reflection in the line of v along ker l. -/
def reflection : V →ₗ[ℝ] V where
  toFun x := (2*l x) • v - x
  map_add' x y := by
    simp only [map_add,mul_add,add_smul]
    abel
  map_smul' a x := by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul]
    rw [mul_left_comm]

theorem reflection_invol (hv : l v = 1) : Function.Involutive (reflection l v) := by
  intro x
  change (2 * l ((2*l x) • v - x)) • v - ((2*l x) • v - x) = x
  simp only [map_sub,map_smul,smul_eq_mul,hv,mul_one]
  rw [show 2 * l x - l x = l x by ring,sub_sub_cancel]

end Reflection

private theorem build {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : ι → G) (v : ι → V) (l : ι → V →ₗ[ℝ] ℝ)
    (hu : ∀ i, ‖v i‖ ≤ 1) (hb : ∀ i x, |l i x| ≤ ‖x‖)
    (he : ∀ i j, l i (v j) = kernel f g i j) (hdiag : ∀ i, l i (v i) = 1)
    (contract : ∀ i x, ‖reflection (l i) (v i) x‖ ≤ ‖x‖) :
    Nonempty (Frame f g V) := by
  have invol (i : ι) := reflection_invol (l i) (v i) (hdiag i)
  refine ⟨⟨v,l,fun i => reflection (l i) (v i),hu,hb,he,hdiag,fun _ _ => rfl,invol,?_⟩⟩
  intro i x
  exact le_antisymm (contract i x)
    (by simpa only [invol i x] using contract i (reflection (l i) (v i) x))

set_option maxHeartbeats 500000 in
theorem Replacement.frame (h : Replacement f m) [Fintype ι] (g : ι → G) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W), finrank ℝ W ≤ Fintype.card ι ∧ Nonempty (Frame f g W) := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  let p : ι → BoundedContinuousFunction G ℝ := fun i =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (x * g i))
      continuous_of_discreteTopology 1 (fun x => by rw [Real.norm_eq_abs]; exact h.bounded _)
  let S := Submodule.span ℝ (Set.range p)
  let W := ↥S
  letI : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range p)
  let v (i : ι) : W := ⟨p i,Submodule.subset_span (Set.mem_range_self i)⟩
  let l (i : ι) : W →ₗ[ℝ] ℝ := {
    toFun := fun y => y.val (g i)⁻¹
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hdiag (i) : l i (v i) = 1 := by
    change f ((g i)⁻¹ * g i) = 1
    rw [inv_mul_cancel,h.blank]
  let M (i : ι) := g i * m * (g i)⁻¹
  have shift (i : ι) (x : G) (y : BoundedContinuousFunction G ℝ) (hy : y ∈ S) :
      2 * y (g i)⁻¹ * f (x * g i) - y x = y (x * M i) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      change 2 * f ((g i)⁻¹ * g j) * f (x * g i) - f (x * g j) = f (x * M i * g j)
      have he := h.restart (x * g i) ((g i)⁻¹ * g j)
      rw [show x * g i * ((g i)⁻¹ * g j) = x * g j by group,
        show x * g i * m * ((g i)⁻¹ * g j) = x * M i * g j by unfold M; group] at he
      linarith
    | zero => simp
    | add y z _ _ hy hz =>
      simp only [BoundedContinuousFunction.add_apply]
      rw [← hy,← hz]
      ring
    | smul a y _ hy =>
      simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul]
      rw [← hy]
      ring
  have contract (i : ι) (y : W) : ‖reflection (l i) (v i) y‖ ≤ ‖y‖ := by
    change ‖(reflection (l i) (v i) y).val‖ ≤ ‖y.val‖
    apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    change ‖2 * y.val (g i)⁻¹ * f (x * g i) - y.val x‖ ≤ _
    rw [shift i x y.val y.property]
    exact y.val.norm_coe_le_norm (x * M i)
  refine ⟨W,inferInstance,inferInstance,inferInstance,finrank_range_le_card p,
    build g v l ?_ ?_ (fun _ _ => rfl) hdiag contract⟩
  · intro i
    change ‖p i‖ ≤ 1
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => by
      rw [Real.norm_eq_abs]
      exact h.bounded (x * g i)
  · intro i x
    rw [← Real.norm_eq_abs]
    exact x.val.norm_coe_le_norm (g i)⁻¹

end Distinctions.Comparison
