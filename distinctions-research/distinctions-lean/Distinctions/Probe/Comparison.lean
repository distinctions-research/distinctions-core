module

public import Distinctions.Probe.Series
public import Distinctions.Comparison.Dimension

@[expose] public section

/-!
# From resolved probe experiments to an orthogonal comparison model

The kernel sum gives an aggregate response independent of the remote
setting. Its least dimension is governed by the ranks of finite
*limiting* Gram matrices. These ranks are different from the insertion
rank used in the sufficient hypothesis on a single control.
-/

noncomputable section
namespace Distinctions.Probe
open Filter Topology
variable {G Y Ω : Type} [Group G] [Fintype Ω]

namespace ProbeKernels
variable (P : ProbeKernels G Y Ω)

def response (y : Y) (g : G) := ∑ w, P.K y w 1 g

theorem response_independent (y z : Y) : P.response y = P.response z :=
  funext fun g => P.common y z 1 g

omit [Group G] in
theorem resolved_positive (y : Y) (w : Ω) {ι : Type} [Fintype ι] (g : ι → G) :
    Comparison.Positive (fun i j => P.K y w (g i) (g j)) := by
  let e := Fintype.equivFin ι
  have h : (Matrix.of fun i j => P.K y w (g i) (g j)).PosSemidef := by
    have h' := (P.positive y w _ (g ∘ e.symm)).submatrix e
    convert h' using 1
    ext i j
    simp [Matrix.submatrix_apply]
  constructor
  · intro i j
    simpa using h.1.apply j i
  intro x
  have ht := h.2 x
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,Matrix.of_apply,Finset.mul_sum] at ht
  refine ht.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

theorem response_positive (y : Y)
    (hl : ∀ w a i j, P.K y w (a*i) (a*j) = P.K y w i j) :
    Comparison.PositiveKernel (P.response y) := by
  intro ι inst g
  have he (i j : ι) :
      Comparison.kernel (P.response y) g i j = ∑ w, P.K y w (g i) (g j) := by
    apply Finset.sum_congr rfl
    intro w _
    simpa using hl w (g i)⁻¹ (g i) (g j)
  constructor
  · intro i j
    rw [he,he]
    exact Finset.sum_congr rfl fun w _ => (P.resolved_positive y w g).symm i j
  intro a
  simp only [he,Finset.mul_sum]
  simp_rw [show ∀ i, (∑ j, ∑ w, a i * a j * P.K y w (g i) (g j)) =
    ∑ w, ∑ j, a i * a j * P.K y w (g i) (g j) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun w _ => (P.resolved_positive y w g).test a

theorem model (y : Y) (hl : ∀ w a i j, P.K y w (a*i) (a*j) = P.K y w i j) :
    Comparison.Extends (P.response y) ∧ Comparison.OrthogonalModel (P.response y) ∧
    (Set.Nonempty (Comparison.modelDimensions (P.response y)) ↔
      BddAbove (Comparison.gramRanks (P.response y))) := by
  have hp := P.response_positive y hl
  have h₁ : P.response y 1 = 1 := P.normalized y 1
  exact ⟨(hp.model h₁).extends_group, hp.model h₁, hp.finite_model_iff h₁⟩

end ProbeKernels

namespace Counts.Series
variable {H A : Type} [Group H] [Countable G] [Countable Y]

/-- One subsequence works for all requested calibrations. The marker
group G and the physical history group H can be different. -/
theorem reconstruct (L : Y → Ω → Series G H)
    (hn : ∀ n y i, ∑ w, (L y w).K n i i = 1)
    (hk : ∀ n y z i j, ∑ w, (L y w).K n i j = ∑ w, (L z w).K n i j)
    (hl : ∀ n y w a i j, (L y w).K n (a*i) (a*j) = (L y w).K n i j)
    (g : A → G) (mass : Y → Ω → ℝ) (minus : A → Y → Ω → ℝ)
    (hm : ∀ y w, Tendsto (fun n => (L y w).K n 1 1) atTop (𝓝 (mass y w)))
    (hdist : ∀ x y w, Tendsto (fun n => ((L y w).K n 1 1 - (L y w).K n 1 (g x)) / 2)
      atTop (𝓝 (minus x y w))) :
    ∃ P : ProbeKernels G Y Ω,
      (∀ y w a i j, P.K y w (a*i) (a*j) = P.K y w i j) ∧
      (∀ y w, P.K y w 1 1 = mass y w) ∧
      (∀ x y w, (P.K y w 1 1 - P.K y w 1 (g x)) / 2 = minus x y w) ∧
      ∀ y, Comparison.Extends (P.response y) ∧ Comparison.OrthogonalModel (P.response y) := by
  have hp (n : ℕ) (y : Y) (w : Ω) (i : G) : 0 ≤ (L y w).K n i i := by
    have h := (L y w).valid 0 n
    rw [K, h.diag, ← h.flat i]
    exact (L y w).positive _ _
  obtain ⟨P,hi,hw,hc⟩ := extract_calibrated (fun n y w => (L y w).K n)
    (fun n y w => ((L y w).valid 0 n).symmetric)
    (fun n y w i j => (((L y w).valid 0 n).diag i).trans (((L y w).valid 0 n).diag j).symm)
    hp hn hk hl (fun y w => (L y w).lower) g mass minus hm hdist
  exact ⟨P,hi,hw,hc,fun y => ⟨(P.model y (hi y)).1,(P.model y (hi y)).2.1⟩⟩

end Counts.Series
end Distinctions.Probe
