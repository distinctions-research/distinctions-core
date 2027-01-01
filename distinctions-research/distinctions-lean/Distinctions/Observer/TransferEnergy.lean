module

public import Distinctions.Core.FiniteMatrixQuantum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Accounting for a carrier that already holds a quantum state

All Kraus families act on the same memory. Its input is maximally
mixed. We keep traces unnormalized until the last step. The two sums
of squared norms below differ in the order of the factors. Cycling
the scalar trace leaves freedom to use the cheaper sum on each sector.
-/

noncomputable section
namespace Distinctions.Observer.Transfer

open Matrix Finset
open scoped ComplexOrder

abbrev Box (I : Type) := Matrix I I ℂ
variable {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype L]

def Complete (A : J → Box I) : Prop := ∑ j, (A j)ᴴ * A j = 1

structure Sharp (P : Box I) : Prop where
  adjoint : Pᴴ = P
  twice : P * P = P

theorem Sharp.other {P : Box I} (h : Sharp P) : Sharp (1 - P) where
  adjoint := by rw [conjTranspose_sub, conjTranspose_one,h.adjoint]
  twice := by rw [sub_mul,one_mul,mul_sub,mul_one,h.twice,sub_self,sub_zero]

def energy (M : Box I) := (Mᴴ * M).trace.re
def size (P : Box I) := P.trace.re
def output (A : J → Box I) := ∑ i, A i * (A i)ᴴ
def weight (A : J → Box I) (P : Box I) := (P * output A).trace.re
def score (A : J → Box I) (B : L → Box I) :=
  ∑ u : J × L, ‖(B u.2 * A u.1).trace‖^2

omit [DecidableEq I] in
theorem energy_pos (M : Box I) : 0 ≤ energy M :=
  FiniteMatrixQuantum.trace_re_nonneg (posSemidef_conjTranspose_mul_self M)

omit [DecidableEq I] in
theorem Sharp.size_nonneg {P : Box I} (h : Sharp P) : 0 ≤ size P := by
  have hn := energy_pos P
  rwa [energy,h.adjoint,h.twice] at hn

theorem conserve {A : J → Box I} (h : Complete A) (M : Box I) :
    ∑ i, energy (A i * M) = energy M := by
  simp only [energy,conjTranspose_mul,Matrix.mul_assoc,← Complex.re_sum,← trace_sum]
  unfold Complete at h
  rw [←Finset.mul_sum]
  simp_rw [← Matrix.mul_assoc (A _)ᴴ]
  rw [← Finset.sum_mul,h,Matrix.one_mul]

omit [DecidableEq I] in
theorem left_weight (A : J → Box I) {P : Box I} (h : Sharp P) :
    ∑ i, energy (P * A i) = weight A P := by
  rw [weight,output,Finset.mul_sum,trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [energy,conjTranspose_mul,h.adjoint,Matrix.mul_assoc,← Matrix.mul_assoc P,
    h.twice,trace_mul_comm,Matrix.mul_assoc]

theorem correct_sum {A : J → Box I} {B : L → Box I} {P : Box I}
    (ha : Complete A) (hb : Complete B) (h : Sharp P) :
    ∑ u : J × L, energy (A u.1 * (B u.2 * P)) = size P := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [conserve ha]
  rw [conserve hb,energy,h.adjoint,h.twice]
  rfl

theorem error_sum (A : J → Box I) {B : L → Box I} {Q : Box I}
    (hb : Complete B) (h : Sharp Q) :
    ∑ u : J × L, energy (B u.2 * (Q * A u.1)) = weight A Q := by
  rw [Fintype.sum_prod_type]
  simp_rw [conserve hb]
  exact left_weight A h

omit [DecidableEq I] in
theorem weight_pos (A : J → Box I) {P : Box I} (h : Sharp P) :
    0 ≤ weight A P := by
  rw [← left_weight A h]
  exact sum_nonneg fun _ _ => energy_pos _

theorem total_weight {A : J → Box I} (h : Complete A) :
    weight A 1 = (Fintype.card I : ℝ) := by
  have h1 : Sharp (1 : Box I) := ⟨conjTranspose_one,one_mul _⟩
  rw [← left_weight A h1]
  simp only [Matrix.one_mul]
  have hc := conserve h 1
  simpa [energy] using hc

theorem triangle {T : Type} [Fintype T] (u v : T → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∑ i, ‖u i‖^2 ≤ a^2)
    (hv : ∑ i, ‖v i‖^2 ≤ b^2) :
    ∑ i, ‖u i + v i‖^2 ≤ (a+b)^2 := by
  have h₁ : Real.sqrt (∑ i, ‖u i‖^2) ≤ a :=
    (Real.sqrt_le_iff).mpr ⟨ha,hu⟩
  have h₂ : Real.sqrt (∑ i, ‖v i‖^2) ≤ b :=
    (Real.sqrt_le_iff).mpr ⟨hb,hv⟩
  have hm := (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖u i‖)
    (fun i => ‖v i‖)).trans (mul_le_mul h₁ h₂ (by positivity) ha)
  calc
    _ ≤ ∑ i, (‖u i‖^2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖^2) := by
      apply sum_le_sum
      intro i _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum]
      linarith

end Distinctions.Observer.Transfer
