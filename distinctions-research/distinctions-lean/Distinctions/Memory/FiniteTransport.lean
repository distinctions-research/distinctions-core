module

public import Distinctions.Memory.Geometry

@[expose] public section

/-!
# A finite collection of circuit words serves the whole action

Both tolerances are chosen before the target motion. The estimate is in
operator norm. A word therefore approximates its target on all inputs at
once. Compactness gives existence of a length bound, without a rate.
-/
noncomputable section
namespace Distinctions.Memory.Registration
open Set Branch Module
variable {V J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ V] [FiniteDimensional ℝ J]
  {K : Body V} {H : Body J} {D : Pair K H} (P : Registration D)

theorem finite_library {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ (W : Finset (List (Op V))) (N : ℕ),
      (∀ l ∈ W, l.length ≤ N ∧ ∀ a ∈ l, a ∈ P.smallSteps d) ∧
      ∀ g : P.motions.G, ∃ l ∈ W, dist (P.motions.op g) l.prod < ε := by
  classical
  choose words safe close using fun g => P.approximate g hd he
  let U (g : P.motions.G) := Metric.ball (words g).prod ε
  have hs : range P.motions.op ⊆ ⋃ g, U g := by
    rintro _ ⟨g,rfl⟩
    exact mem_iUnion.mpr ⟨g,close g⟩
  obtain ⟨t,ht⟩ := (isCompact_range P.motions.continuous).elim_finite_subcover
    U (fun _ => Metric.isOpen_ball) hs
  let W := t.image words
  refine ⟨W,W.sup List.length,?_,?_⟩
  · intro l hl
    refine ⟨Finset.le_sup hl,?_⟩
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hl
    exact safe g
  intro g
  obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp (ht (mem_range_self g))
  exact ⟨words k, Finset.mem_image.mpr ⟨k,hk,rfl⟩, h⟩

/-- The same library suffices to carry any boundary state to any other
and back, with error measured in the original ambient norm. -/
theorem finite_transport (hdim : 2 ≤ finrank ℝ K.Dir) {d ε : ℝ}
    (hd : 0 < d) (he : 0 < ε) :
    ∃ (W : Finset (List (Op V))) (N : ℕ),
      (∀ l ∈ W, l.length ≤ N ∧ ∀ a ∈ l, a ∈ P.smallSteps d) ∧
      ∀ x y, (x ∈ K.K ∧ ¬K.Full x) → (y ∈ K.K ∧ ¬K.Full y) →
        ∃ l ∈ W, dist y (l.prod x) < ε := by
  obtain ⟨m,hm⟩ := P.two.anchor.1
  obtain ⟨z,_,hz⟩ := P.compact.exists_isMaxOn ⟨m,hm.1⟩ continuous_norm.continuousOn
  have h : 0 < ‖z‖ + 1 := by positivity
  obtain ⟨W,N,hw,ha⟩ := P.finite_library hd (div_pos he h)
  refine ⟨W,N,hw,?_⟩
  intro x y hx hy
  obtain ⟨g,rfl⟩ := P.transitive_small P.motions hdim hx hy
  obtain ⟨l,hl,hg⟩ := ha g
  refine ⟨l,hl,?_⟩
  rw [dist_eq_norm] at hg ⊢
  calc
    _ ≤ ‖P.motions.op g - l.prod‖ * ‖x‖ := (P.motions.op g - l.prod).le_opNorm x
    _ ≤ ‖P.motions.op g - l.prod‖ * (‖z‖+1) :=
      mul_le_mul_of_nonneg_left ((hz hx.1).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    _ < ε := (lt_div_iff₀ h).mp hg

end Distinctions.Memory.Registration
