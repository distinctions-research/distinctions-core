module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The antisymmetric input on a four-site fork

Order the two-particle configurations of the star with center h and
leaves A, B, C as hA, AB, hB, BC, hC, AC. A vacancy move gives the six-cycle
with successive rates b, a, c, b, a, c. Choose frames by transporting the
two labels around the first five edges. Closing the cycle exchanges them.
In the odd sector this changes just the closing sign.

The result starts from this explicit matrix. It allows arbitrary complex
rates and any diagonal repeated after three steps. In particular the
Laplacian diagonal is (b+c, a+b, a+c) twice. No spectral assumptions.
-/

namespace Fork
open Matrix NormedSpace
abbrev M := Matrix (Fin 6) (Fin 6) ℂ

def odd (a b c u v w : ℂ) : M :=
  !![u,-b,0,0,0,c; -b,v,-a,0,0,0; 0,-a,w,-c,0,0;
     0,0,-c,u,-b,0; 0,0,0,-b,v,-a; c,0,0,0,-a,w]

/-- Signed translation through three edges. -/
def shift : M :=
  !![0,0,0,-1,0,0; 0,0,0,0,-1,0; 0,0,0,0,0,-1;
     1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0]

theorem opposite_zero (A : M) (s : Aᵀ = A) (h : Commute shift A) :
    A 3 0 = 0 := by
  have e := congrArg (fun D : M => D 0 0) h.eq
  have f := congrArg (fun D : M => D 0 3) s
  simp [shift, Matrix.mul_apply, Fin.sum_univ_succ] at e
  simp only [transpose_apply] at f
  linear_combination (f - e) / 2

variable (a b c u v w : ℂ)

theorem symmetric : (odd a b c u v w)ᵀ = odd a b c u v w := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 2500000 in
theorem commutes : Commute shift (odd a b c u v w) := by
  show shift * odd a b c u v w = odd a b c u v w * shift
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, shift, odd]

theorem odd_clearance (z : ℂ) :
    exp (z • odd a b c u v w) 3 0 = 0 := by
  apply opposite_zero
  · rw [← Matrix.exp_transpose, transpose_smul, symmetric]
  · exact ((commutes a b c u v w).smul_right z).exp_right

/-- The unitary specialization for real rates and arbitrary time. -/
theorem fork_dark (x y z t : ℝ) :
    exp ((-Complex.I * t) • odd x y z (y+z) (x+y) (x+z)) 3 0 = 0 :=
  odd_clearance _ _ _ _ _ _ _

end Fork

#print axioms Fork.fork_dark
