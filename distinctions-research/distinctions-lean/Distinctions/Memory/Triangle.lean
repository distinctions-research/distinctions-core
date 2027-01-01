module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# What a Memory Must Do §21

Each individual pair admits a Gram interpretation. The proposed three
records have a negative eigenvalue. The smallest correction in maximum
entry norm, with fixed diagonal, is one half. The optimizer is unique.
-/

noncomputable section
namespace Distinctions.Memory.Triangle
open Matrix

abbrev Triple := Matrix (Fin 3) (Fin 3) ℝ

def adjusted (δ : ℝ) : Triple := of fun i j => if i = j then 1 else -1 + δ

def inferred := adjusted 0
def equilateral := adjusted (1/2)

theorem negative_mode : inferred *ᵥ (fun _ => 1) = fun _ => -1 := by
  ext i
  fin_cases i <;> simp (config := {decide := true}) [mulVec,dotProduct,inferred,adjusted,Fin.sum_univ_succ]

theorem admissible_pair (f : Fin 2 → Fin 3) (hf : Function.Injective f) :
    (inferred.submatrix f f).PosSemidef := by
  constructor
  · exact IsHermitian.ext fun i j => by simp [inferred,adjusted,eq_comm]
  · intro x
    simp [dotProduct, mulVec, Fin.sum_univ_two, inferred, adjusted, hf.eq_iff]
    nlinarith only [sq_nonneg (x 0 - x 1)]

private theorem total_nonneg {A : Triple} (h : A.PosSemidef) :
    0 ≤ ∑ i, ∑ j, A i j := by
  simpa [dotProduct,mulVec] using h.2 (fun _ => 1)

theorem adjusted_total (δ : ℝ) : ∑ i, ∑ j, adjusted δ i j = -3 + 6*δ := by
  simp (config := {decide := true}) [adjusted, Fin.sum_univ_succ]
  ring

theorem impossible : ¬inferred.PosSemidef := by
  intro h
  have he := total_nonneg h
  norm_num [inferred,adjusted_total] at he

theorem equilateral_psd : equilateral.PosSemidef := by
  constructor
  · exact IsHermitian.ext fun i j => by simp [equilateral,adjusted,eq_comm]
  · intro x
    simp (config := {decide := true}) [dotProduct, mulVec, Fin.sum_univ_succ, equilateral, adjusted]
    nlinarith only [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]

/-- All six off-diagonal entries may be perturbed independently. -/
def Fits (δ : ℝ) (A : Triple) :=
  A.PosSemidef ∧ (∀ i, A i i = 1) ∧ ∀ i j, i ≠ j → |A i j - inferred i j| ≤ δ

theorem Fits.le {δ : ℝ} {A : Triple} (h : Fits δ A) (i j : Fin 3) :
    A i j ≤ adjusted δ i j := by
  by_cases he : i = j
  · simp [he,h.2.1,adjusted]
  · have hu := (abs_le.mp (h.2.2 i j he)).2
    simp [inferred, adjusted, he] at hu ⊢
    linarith only [hu]

theorem Fits.lower {δ : ℝ} {A : Triple} (h : Fits δ A) : 1/2 ≤ δ := by
  have hb : 0 ≤ ∑ i, ∑ j, adjusted δ i j :=
    (total_nonneg h.1).trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => h.le i j)
  rw [adjusted_total] at hb
  linarith only [hb]

theorem feasible_iff (δ : ℝ) : (∃ A, Fits δ A) ↔ 1/2 ≤ δ := by
  constructor
  · rintro ⟨A,h⟩
    exact h.lower
  · intro h
    refine ⟨equilateral,equilateral_psd,fun i => by simp [equilateral,adjusted],?_⟩
    intro i j he
    norm_num [equilateral,inferred,adjusted,he]
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]

theorem unique_optimum {A : Triple} (h : Fits (1/2) A) : A = equilateral := by
  ext i j
  have hu := h.le i j
  by_contra hne
  have hl : A i j < adjusted (1/2) i j := lt_of_le_of_ne hu hne
  have ht : (∑ r, ∑ s, A r s) < ∑ r, ∑ s, adjusted (1/2) r s :=
    Finset.sum_lt_sum (fun r _ => Finset.sum_le_sum fun s _ => h.le r s)
      ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun s _ => h.le i s) ⟨j, Finset.mem_univ _, hl⟩⟩
  rw [adjusted_total] at ht
  linarith only [ht,total_nonneg h.1]

end Distinctions.Memory.Triangle
