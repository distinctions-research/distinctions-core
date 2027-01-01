module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# Five patterns from a single insertion

*One Local Probe* §22D. A homogeneous quartic restricted to a plane
uses only five monomials. For the lower bound we use five actual powers
as rows and five inverse powers as contexts. Their matrix factors into
two homogeneous evaluation matrices and the binomial coefficients.
Interpolation by products of four linear forms works even on the axes.
-/

noncomputable section
namespace Distinctions.Probe.Five

open Matrix Submodule

abbrev Index := Fin 5

def mon (x y : ℝ) : Index → ℝ := ![x^4, x^3*y, x^2*y^2, x*y^3, y^4]

/-- Coefficients of the product of four linear forms. -/
def expand (a b : Fin 4 → ℝ) : Index → ℝ :=
  ![a 0 * a 1 * a 2 * a 3,
    b 0 * a 1 * a 2 * a 3 + a 0 * b 1 * a 2 * a 3 +
      a 0 * a 1 * b 2 * a 3 + a 0 * a 1 * a 2 * b 3,
    b 0 * b 1 * a 2 * a 3 + b 0 * a 1 * b 2 * a 3 + b 0 * a 1 * a 2 * b 3 +
      a 0 * b 1 * b 2 * a 3 + a 0 * b 1 * a 2 * b 3 + a 0 * a 1 * b 2 * b 3,
    a 0 * b 1 * b 2 * b 3 + b 0 * a 1 * b 2 * b 3 +
      b 0 * b 1 * a 2 * b 3 + b 0 * b 1 * b 2 * a 3,
    b 0 * b 1 * b 2 * b 3]

theorem expand_eq (a b : Fin 4 → ℝ) (x y : ℝ) :
    ∑ k, expand a b k * mon x y k = ∏ k, (a k*x + b k*y) := by
  simp [expand, mon, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

private def other (i : Index) (k : Fin 4) : Index := i + k.succ

private theorem other_ne : ∀ i k, other i k ≠ i := by decide

private theorem other_covers : ∀ i j, i ≠ j → ∃ k, other i k = j := by decide

/-- The five points represent distinct directions in the real plane. -/
def Separated (x y : Index → ℝ) := ∀ i j, i ≠ j → x i * y j - y i * x j ≠ 0

def evaluation (x y : Index → ℝ) : Matrix Index Index ℝ :=
  of fun k i => mon (x i) (y i) k

theorem evaluation_det {x y : Index → ℝ} (h : Separated x y) :
    (evaluation x y).det ≠ 0 := by
  let a (i : Index) := fun k => y (other i k)
  let b (i : Index) := fun k => -x (other i k)
  let d (i j : Index) := ∏ k, (a i k * x j + b i k * y j)
  have hd (i) : d i i ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    dsimp only [a,b]
    rw [neg_mul, ← sub_eq_add_neg, mul_comm, mul_comm (x (other i k))]
    exact h i _ (other_ne i k).symm
  have hz (i j) (hij : i ≠ j) : d i j = 0 := by
    obtain ⟨k,hk⟩ := other_covers i j hij
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [a,b,hk,mul_comm])
  let D : Matrix Index Index ℝ := of fun i k => expand (a i) (b i) k / d i i
  apply Matrix.det_ne_zero_of_left_inverse (B := D)
  ext i j
  simp only [D, evaluation, Matrix.mul_apply, Matrix.of_apply, div_mul_eq_mul_div,
    ← Finset.sum_div, expand_eq, Matrix.one_apply]
  change d i j / d i i = _
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, div_self (hd i)]
  · rw [if_neg hij, hz i j hij, zero_div]

/-- The matrix of fourth powers of pairwise oriented areas is nonsingular. -/
theorem area_det {x y : Index → ℝ} (h : Separated x y) :
    (of fun i j => (x i * y j - y i * x j)^4).det ≠ 0 := by
  let w : Index → ℝ := ![1, -4, 6, -4, 1]
  have he : (of fun i j => (x i * y j - y i * x j)^4) =
      (evaluation x y)ᵀ * diagonal w * evaluation y x := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, evaluation, transpose_apply, of_apply]
    simp [Fin.sum_univ_succ, mon, w]
    ring
  have hw : (diagonal w).det ≠ 0 := by
    rw [det_diagonal]
    norm_num [Fin.prod_univ_succ, w]
  have h' : Separated y x := fun i j hij => sub_ne_zero.mpr (sub_ne_zero.mp (h i j hij)).symm
  rw [he, det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero (evaluation_det h) hw) (evaluation_det h')

/-- Five inverse-power contexts suffice if the first five powers have
distinct angles modulo π. No density or limit argument enters the rank. -/
theorem sin_det {θ : ℝ}
    (h : ∀ i j : Index, i ≠ j → Real.sin (i.val * θ - j.val * θ) ≠ 0) :
    (of fun i j : Index => Real.sin (i.val * θ - j.val * θ)^4).det ≠ 0 := by
  let x := fun i : Index => Real.sin (i.val * θ)
  let y := fun i : Index => Real.cos (i.val * θ)
  have hs : Separated x y := by
    intro i j hij
    simpa only [Real.sin_sub] using h i j hij
  have he : (of fun i j : Index => Real.sin (i.val * θ - j.val * θ)^4) =
      (of fun i j => (x i * y j - y i * x j)^4) := by
    ext i j
    simp only [of_apply, Real.sin_sub, x, y]
  rw [he]
  exact area_det hs

variable {C : Type*}

/-- Context-dependent coefficients for the five homogeneous terms. -/
def QuarticRows (θ : ℝ) (A : ℤ → C → ℝ) : Prop :=
  ∃ b : C → Index → ℝ, ∀ j c, A j c =
    ∑ k, b c k * mon (Real.cos (j * θ)) (Real.sin (j * θ)) k

def patterns (A : ℤ → C → ℝ) := span ℝ (Set.range A)

theorem upper {θ : ℝ} {A : ℤ → C → ℝ} (h : QuarticRows θ A) :
    Module.Finite ℝ (patterns A) ∧ Module.finrank ℝ (patterns A) ≤ 5 := by
  obtain ⟨b,hb⟩ := h
  let B : Index → C → ℝ := fun k c => b c k
  let S := span ℝ (Set.range B)
  have hs : patterns A ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    have he : A j = ∑ k, mon (Real.cos (j * θ)) (Real.sin (j * θ)) k • B k := by
      funext c
      simp only [hb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B, mul_comm]
    rw [he]
    exact S.sum_mem fun k _ => S.smul_mem _ (Submodule.subset_span (Set.mem_range_self k))
  letI : Module.Finite ℝ S := Module.Finite.span_of_finite _ (Set.finite_range B)
  exact ⟨Module.Finite.of_injective (Submodule.inclusion hs) (Submodule.inclusion_injective hs),
    (Submodule.finrank_mono hs).trans (finrank_range_le_card B)⟩

/-- Exact insertion rank. A linear combination of context evaluations is
allowed, so for joint readouts one may sum the two remote outcomes. -/
theorem exact_rank {θ : ℝ} {A : ℤ → C → ℝ} (h : QuarticRows θ A)
    (hθ : ∀ i j : Index, i ≠ j → Real.sin (i.val * θ - j.val * θ) ≠ 0)
    (test : (C → ℝ) →ₗ[ℝ] (Index → ℝ))
    (ht : ∀ i j : Index, test (A i.val) j = Real.sin (i.val * θ - j.val * θ)^4) :
    Module.finrank ℝ (patterns A) = 5 := by
  obtain ⟨hf,hu⟩ := upper h
  refine le_antisymm hu ?_
  let v : Index → C → ℝ := fun i => A i.val
  have hi : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp test
    have he : test ∘ v = (of fun i j : Index => Real.sin (i.val * θ - j.val * θ)^4).row :=
      funext fun i => funext fun j => ht i j
    rw [he]
    exact Matrix.linearIndependent_rows_of_det_ne_zero (sin_det hθ)
  have hs : span ℝ (Set.range v) ≤ patterns A := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact Set.mem_range_self _
  rw [← show Fintype.card Index = 5 from rfl, ← finrank_span_eq_card hi]
  exact Submodule.finrank_mono hs

end Distinctions.Probe.Five
