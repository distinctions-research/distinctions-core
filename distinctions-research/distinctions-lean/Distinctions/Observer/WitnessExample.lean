module

public import Distinctions.Observer.WitnessFour
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Three questions leave a two-axis counterexample

Two real bits. The first index runs fastest. Dephasing the second bit
preserves Z and X on the first, and Z on the second. Their listed
correlations determine the complete dephased density.
-/
namespace Distinctions.Observer.Witness.Example
open Matrix
noncomputable section
abbrev M := Mat (Fin 4)

def A : M := !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]
def B : M := !![0,1,0,0; 1,0,0,0; 0,0,0,1; 0,0,1,0]
def C : M := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
def D : M := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]

theorem a : Sharp A := by
  constructor
  · show Aᴴ = A
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply, Fin.sum_univ_succ,Matrix.one_apply]

theorem b : Sharp B := by
  constructor
  · show Bᴴ = B
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.mul_apply, Fin.sum_univ_succ,Matrix.one_apply]

theorem c : Sharp C := by
  constructor
  · show Cᴴ = C
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [C,Matrix.mul_apply, Fin.sum_univ_succ,Matrix.one_apply]

theorem d : Sharp D := by
  constructor
  · show Dᴴ = D
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [D]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [D,Matrix.mul_apply, Fin.sum_univ_succ,Matrix.one_apply]

theorem ab : Anti A B := by
  unfold Anti
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,B,Matrix.mul_apply, Fin.sum_univ_succ]

theorem cd : Anti C D := by
  unfold Anti
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [C,D,Matrix.mul_apply, Fin.sum_univ_succ]

theorem ac : Com A C := by
  unfold Com
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,C,Matrix.mul_apply, Fin.sum_univ_succ]

theorem ad : Com A D := by
  unfold Com
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,D,Matrix.mul_apply, Fin.sum_univ_succ]

theorem bc : Com B C := by
  unfold Com
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,C,Matrix.mul_apply, Fin.sum_univ_succ]

theorem bd : Com B D := by
  unfold Com
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,D,Matrix.mul_apply, Fin.sum_univ_succ]

def pair : Pair Bool Bool (Fin 4) where
  G t := if t then B else A
  L t := if t then D else C
  g := by intro t; cases t; exact a; exact b
  l := by intro t; cases t; exact c; exact d
  gg := by
    intro i j h
    cases i <;> cases j
    · contradiction
    · exact ab
    · exact (neg_eq_iff_eq_neg.mp (Eq.symm ab))
    · contradiction
  ll := by
    intro i j h
    cases i <;> cases j
    · contradiction
    · exact cd
    · exact (neg_eq_iff_eq_neg.mp (Eq.symm cd))
    · contradiction
  gl := by
    intro i j
    cases i <;> cases j
    · exact ac
    · exact ad
    · exact bc
    · exact bd

end
end Distinctions.Observer.Witness.Example
