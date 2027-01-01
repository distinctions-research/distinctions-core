module

public import Distinctions.Physics.Branches

@[expose] public section

/-! # Transporting both settings of a CHSH experiment across branch families -/

noncomputable section
namespace Distinctions.Physics.Branches
open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {F : Vectors ι} {M : Vectors κ} {d e : Fin 2 → ℂ}

omit [DecidableEq ι] in
theorem gauged_form (F : Vectors ι) (d : Fin 2 → ℂ) (B : Op ι) :
    (F * diagonal d)ᴴ * B * (F * diagonal d) = gauge d (Fᴴ * B * F) := by
  simp only [gauge, conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem gauged_gram (F : Vectors ι) (d : Fin 2 → ℂ) :
    (F * diagonal d)ᴴ * (F * diagonal d) = gauge d (Fᴴ * F) := by
  simp only [gauge, conjTranspose_mul, Matrix.mul_assoc]

theorem forward_test (h : Fᴴ * F = gauge d (Mᴴ * M)) {B : Op ι} (hb : Binary B) :
    ∃ C : Op κ, Binary C ∧ Fᴴ * B * F = gauge d (Mᴴ * C * M) := by
  rw [← gauged_gram] at h
  obtain ⟨C,hc,he⟩ := gram_test h hb
  exact ⟨C,hc,he.symm.trans (gauged_form M d C)⟩

theorem backward_test (h : Fᴴ * F = gauge d (Mᴴ * M)) {C : Op κ} (hc : Binary C) :
    ∃ B : Op ι, Binary B ∧ Fᴴ * B * F = gauge d (Mᴴ * C * M) := by
  rw [← gauged_gram] at h
  obtain ⟨B,hb,he⟩ := gram_test h.symm hc
  exact ⟨B,hb,he.trans (gauged_form M d C)⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem transport_mean {B : Op ι} {C : Op κ}
    (h : Fᴴ * B * F = gauge d (Mᴴ * C * M)) (e : Fin 2 → ℂ) (G A : Qubit) :
    mean (reduced F (gauge e G)) (A ⊗ₖ B) =
    mean (reduced M G) (gauge (d*e) A ⊗ₖ C) := by
  rw [reduced_mean, reduced_mean, h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [gauge_apply, Pi.mul_apply, StarMul.star_mul]
  ring

omit [DecidableEq ι] [DecidableEq κ] in
theorem transport_bell {B B' : Op ι} {C C' : Op κ}
    (h : Fᴴ * B * F = gauge d (Mᴴ * C * M)) (h' : Fᴴ * B' * F = gauge d (Mᴴ * C' * M))
    (e : Fin 2 → ℂ) (G A A' : Qubit) :
    mean (reduced F (gauge e G)) (bell A A' B B') =
    mean (reduced M G) (bell (gauge (d*e) A) (gauge (d*e) A') C C') := by
  simp only [bell, mean_add, mean_sub, transport_mean h, transport_mean h']

def scores (ρ : Op (Fin 2 × ι)) : Set ℝ :=
  {s | ∃ (A A' : Qubit) (B B' : Op ι), Binary A ∧ Binary A' ∧ Binary B ∧ Binary B' ∧
    |mean ρ (bell A A' B B')| = s}

theorem scores_eq (h : Fᴴ * F = gauge d (Mᴴ * M)) (hd : ∀ i, ‖d i‖ = 1)
    (he : ∀ i, ‖e i‖ = 1) (G : Qubit) :
    scores (reduced F (gauge e G)) = scores (reduced M G) := by
  have hp (i : Fin 2) : ‖(d*e) i‖ = 1 := by rw [Pi.mul_apply, norm_mul, hd, he, mul_one]
  ext s
  constructor
  · rintro ⟨A,A',B,B',ha,ha',hb,hb',rfl⟩
    obtain ⟨C,hc,h₁⟩ := forward_test h hb
    obtain ⟨C',hc',h₂⟩ := forward_test h hb'
    exact ⟨_,_,C,C',gauge_test hp ha,gauge_test hp ha',hc,hc',
      congrArg abs (transport_bell h₁ h₂ e G A A').symm⟩
  · rintro ⟨A,A',C,C',ha,ha',hc,hc',rfl⟩
    obtain ⟨B,hb,h₁⟩ := backward_test h hc
    obtain ⟨B',hb',h₂⟩ := backward_test h hc'
    obtain ⟨X,hx,rfl⟩ := gauge_surjective hp ha
    obtain ⟨Y,hy,rfl⟩ := gauge_surjective hp ha'
    exact ⟨X,Y,B,B',hx,hy,hb,hb',congrArg abs (transport_bell h₁ h₂ e G X Y)⟩

end Distinctions.Physics.Branches
