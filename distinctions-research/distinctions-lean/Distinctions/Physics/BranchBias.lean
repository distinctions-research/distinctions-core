module

public import Distinctions.Physics.BranchThreshold

@[expose] public section

/-!
# Giving the threshold an operational meaning

A binary test scores half the difference of the expectations on the
two branches. Maximizing over signed tests also optimizes the equal-prior
success probability (1 + score)/2. Both fragments may have any finite size.
-/

noncomputable section
namespace Distinctions.Physics.Branches
open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {ι μ : Type} [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ]
  {F : Vectors ι} {E : Vectors μ}

def discrimination (F : Vectors ι) (B : Op ι) :=
  ((Fᴴ * B * F) 0 0 - (Fᴴ * B * F) 1 1).re / 2

def biases (F : Vectors ι) : Set ℝ :=
  {s | ∃ B : Op ι, Binary B ∧ discrimination F B = s}

omit [DecidableEq ι] [DecidableEq μ] in
private theorem invariant {d : Fin 2 → ℂ} (hd : ∀ i, ‖d i‖ = 1)
    {B : Op ι} {C : Op μ} (h : Fᴴ * B * F = gauge d (Eᴴ * C * E)) :
    discrimination F B = discrimination E C := by
  have hdiag (i : Fin 2) : (Fᴴ * B * F) i i = (Eᴴ * C * E) i i := by
    rw [h, gauge_apply, mul_comm _ (d i), ← mul_assoc, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hd, one_pow, Complex.ofReal_one, one_mul]
  rw [discrimination, hdiag, hdiag]
  rfl

private theorem bias_eq {d : Fin 2 → ℂ} (hd : ∀ i, ‖d i‖ = 1)
    (h : Fᴴ * F = gauge d (Eᴴ * E)) : biases F = biases E := by
  ext s
  constructor
  · rintro ⟨B,hb,rfl⟩
    obtain ⟨C,hc,he⟩ := forward_test h hb
    exact ⟨C,hc,(invariant hd he).symm⟩
  · rintro ⟨C,hc,rfl⟩
    obtain ⟨B,hb,he⟩ := backward_test h hc
    exact ⟨B,hb,invariant hd he⟩

private theorem frame_bias (u v : ℝ) (B : Qubit) :
    discrimination (frame u v) B = (2*u*v) * ((B 0 1).re + (B 1 0).re) / 2 := by
  simp [discrimination, frame, mul_apply, Fin.sum_univ_two, Complex.mul_re]
  ring

private theorem offdiag {B : Qubit} (h : Binary B) : (B 0 1).re + (B 1 0).re ≤ 2 := by
  have p := h.plus.re_dotProduct_nonneg ![1,-1]
  have m := h.minus.re_dotProduct_nonneg ![1,1]
  simp [dotProduct, mulVec, Fin.sum_univ_two, one_apply] at p m
  linarith

theorem optimal_bias (hf : UnitCols F) : IsGreatest (biases F) (bias F) := by
  obtain ⟨u,v,d,_,hb,hd,hg⟩ := canonical hf
  rw [bias_eq hd hg]
  constructor
  · refine ⟨X,reflection_binary X_reflection,?_⟩
    rw [frame_bias, ← hb]
    norm_num [X]
  · rintro _ ⟨B,hB,rfl⟩
    rw [frame_bias, ← hb]
    have h := mul_le_mul_of_nonneg_left (offdiag hB) (show 0 ≤ bias F from Real.sqrt_nonneg _)
    linarith

/-- The two optimal discrimination biases determine whether a CHSH violation
exists. In particular the equality case gives no violation. -/
theorem operational_threshold (hf : UnitCols F) (he : UnitCols E) {d e : ℝ}
    (hd : IsGreatest (biases F) d) (he' : IsGreatest (biases E) e) :
    Density (joint F E) ∧
    IsGreatest (scores (partialTrace (joint F E))) (2 * max 1 (Real.sqrt (1+d^2-e^2))) ∧
    ((∃ s ∈ scores (partialTrace (joint F E)), 2 < s) ↔ e < d) := by
  rw [hd.unique (optimal_bias hf), he'.unique (optimal_bias he)]
  refine ⟨joint_density hf he,threshold hf he,?_⟩
  obtain ⟨u,v,d,hh,hb,hd,hg⟩ := canonical hf
  obtain ⟨e,he₁,heq⟩ := gram_gauge he
  rw [discard, heq, scores_eq hg hd he₁, canonical_reduced]
  exact product_violation_iff hh (bias_relation he) hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Distinctions.Physics.Branches
