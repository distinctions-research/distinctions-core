module

public import Spacetime.D28Turns
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Why two assignments can pass the same test

The graph proof in D28 uses a capacity of two. Here the same ceiling follows
from a strictly greater than half score for each job, on one common input,
and a quarter bound on cross overlaps. Complex spaces can be viewed as real
inner product spaces. Normalizing the input is unnecessary.

The realization of the tests by joint Bell projectors, the quarter bound for
those projectors and the third-return weights in A3 are external inputs.
-/

namespace Turns

open Finset SimpleGraph
open scoped RealInnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three projected scores sum to at most three halves of the input mass.
Even a one-sided projection inequality suffices. -/
theorem triple_mass (v a b c : H)
    (pa : ‖a‖^2 ≤ ⟪v,a⟫) (pb : ‖b‖^2 ≤ ⟪v,b⟫) (pc : ‖c‖^2 ≤ ⟪v,c⟫)
    (ab : ⟪a,b⟫ ≤ ‖a‖ * ‖b‖ / 4)
    (ac : ⟪a,c⟫ ≤ ‖a‖ * ‖c‖ / 4)
    (bc : ⟪b,c⟫ ≤ ‖b‖ * ‖c‖ / 4) :
    2 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) ≤ 3 * ‖v‖^2 := by
  have gap := sq_nonneg ‖(3:ℝ) • v - (2:ℝ) • (a+b+c)‖
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, norm_add_sq_real, inner_add_left, inner_add_right,
    abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_of_pos (show (0:ℝ) < 3 by norm_num)] at gap
  linarith only [gap, pa, pb, pc, ab, ac, bc,
    sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

/-- The same input v supplies every score in the set P. The outputs only
need to satisfy the projection and separation bounds at that input. -/
structure JointScores (P : Finset ι) (v : H) (u : ι → H) : Prop where
  project : ∀ i ∈ P, ‖u i‖^2 ≤ ⟪v,u i⟫
  pass : ∀ i ∈ P, ‖v‖^2 < 2 * ‖u i‖^2
  cross : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ⟪u i,u j⟫ ≤ ‖u i‖ * ‖u j‖ / 4

theorem JointScores.capacity {P : Finset ι} {v : H} {u : ι → H}
    (s : JointScores P v u) : P.card ≤ 2 := by
  by_contra! many
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp many
  have bound := triple_mass v (u i) (u j) (u k) (s.project i hi) (s.project j hj)
    (s.project k hk) (s.cross i hi j hj ij) (s.cross i hi k hk ik) (s.cross j hj k hk jk)
  linarith only [bound, s.pass i hi, s.pass j hj, s.pass k hk]

/-- A projector formulation. The product condition is a pointwise norm bound
on each composition, not the desired cardinality restriction. -/
theorem JointScores.of_projectors (P : Finset ι) (v : H) (A : ι → H → H)
    (selfAdj : ∀ i ∈ P, ∀ x y, ⟪A i x,y⟫ = ⟪x,A i y⟫)
    (idem : ∀ i ∈ P, ∀ x, A i (A i x) = A i x)
    (pass : ∀ i ∈ P, ‖v‖^2 < 2 * ‖A i v‖^2)
    (product : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∀ x, ‖A i (A j x)‖ ≤ ‖x‖ / 4) :
    JointScores P v (fun i => A i v) := by
  refine ⟨?_,pass,?_⟩
  · intro i hi
    rw [← real_inner_self_eq_norm_sq, selfAdj i hi, idem i hi]
  · intro i hi j hj ne
    have small := product i hi j hj ne (A j v)
    rw [idem j hj] at small
    calc
      ⟪A i v,A j v⟫ = ⟪A i v,A i (A j v)⟫ := by
        rw [← selfAdj i hi (A i v), idem i hi]
      _ ≤ ‖⟪A i v,A i (A j v)⟫‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖A i v‖ * ‖A i (A j v)‖ := norm_inner_le_norm _ _
      _ ≤ ‖A i v‖ * (‖A j v‖ / 4) := mul_le_mul_of_nonneg_left small (norm_nonneg _)
      _ = ‖A i v‖ * ‖A j v‖ / 4 := (mul_div_assoc _ _ _).symm

/-- Exact half is possible at all three outputs when the cross bound is sharp.
This example concerns abstract vectors, independent of any Bell realization. -/
theorem half_boundary :
    ∃ (v : EuclideanSpace ℝ (Fin 5)) (u : Fin 3 → EuclideanSpace ℝ (Fin 5)),
      ‖v‖^2 = 8 ∧
      (∀ i, ⟪v,u i⟫ = ‖u i‖^2 ∧ ‖v‖^2 = 2 * ‖u i‖^2) ∧
      (∀ i j, i ≠ j → ⟪u i,u j⟫ = ‖u i‖ * ‖u j‖ / 4) := by
  let v : EuclideanSpace ℝ (Fin 5) := !₂[0,0,0,2,2]
  let u : Fin 3 → EuclideanSpace ℝ (Fin 5) :=
    ![!₂[1,-1,0,1,1], !₂[0,1,-1,1,1], !₂[-1,0,1,1,1]]
  have size (i : Fin 3) : ‖u i‖ = 2 := by
    have e : ⟪u i,u i⟫ = 4 := by
      rw [PiLp.inner_apply]
      fin_cases i <;> norm_num [u, Fin.sum_univ_succ]
    rw [real_inner_self_eq_norm_sq] at e
    nlinarith [norm_nonneg (u i)]
  have base : ‖v‖^2 = 8 := by
    rw [← real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply]
    norm_num [v, Fin.sum_univ_succ]
  refine ⟨v,u,base,?_,?_⟩
  · intro i
    rw [base, size]
    fin_cases i <;> norm_num [u, v, PiLp.inner_apply, Fin.sum_univ_succ]
  · intro i j ne
    rw [size,size]
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | norm_num [u, PiLp.inner_apply, Fin.sum_univ_succ]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

local notation "D" => diag G

/-- The witnesses vary by square. Within a square all delivered pairs
are scored jointly on the same input, with no capacity assumption. -/
def ScoredDelivery (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ x z : V, x ≠ z → ∀ b ∈ D x z, ∀ a ∈ D x z, a ≠ b →
    ∃ (P : Finset (V × V)) (v : E) (u : V × V → E), JointScores P v u ∧
      (∀ j ∈ D x z, j ≠ b → j ≠ a → (j,j) ∈ P) ∧
      ((D x z).card = 2 → Contains G b a x z P)

theorem delivered_of_scores (s : ScoredDelivery G H) : Delivered G := by
  intro x z xz b hb a ha ab
  obtain ⟨P, v, u, hs, diag, bypass⟩ := s x z xz b hb a ha ab
  exact ⟨P, hs.capacity, diag, bypass⟩

end Turns

#print axioms Turns.JointScores.of_projectors
#print axioms Turns.half_boundary
#print axioms Turns.delivered_of_scores
