module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# The polarized pair lemma

Use the singlet as the first basis vector and one triplet vector for
each of three axes. Coefficients may be operators on arbitrary remaining
factors. The row calculation itself works for any finite number of axes.
-/

namespace Distinctions.Observer.Places

open Matrix
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A]

/-- The index none is the singlet, some a its image under the first local sign. -/
abbrev Blocks (ι A : Type*) := Matrix (Option ι) (Option ι) A

/-- The normalized difference of two aligned signs in this basis. -/
def bridge (a : ι) : Blocks ι A :=
  Matrix.of fun i j =>
    if i = none then if j = some a then 1 else 0
    else if i = some a then if j = none then 1 else 0 else 0

theorem bridge_singlet (a : ι) (M : Blocks ι A) (j : Option ι) :
    (bridge (A := A) a * M) none j = M (some a) j := by
  simp [Matrix.mul_apply, bridge, ite_mul]

theorem bridge_triplet (a : ι) (M : Blocks ι A) (j : Option ι) :
    (bridge (A := A) a * M) (some a) j = M none j := by
  simp [Matrix.mul_apply, bridge, ite_mul]

variable [StarRing A]

/-- Only the support tests on axes and on pairwise sums are required. -/
structure Supported (M : ι → Blocks ι A) : Prop where
  adjoint : ∀ a, (M a)ᴴ = M a
  axis : ∀ a, bridge a * M a = 0
  combined : ∀ a b, (bridge a + bridge b) * (M a + M b) = 0

namespace Supported
variable {M : ι → Blocks ι A} (p : Supported M)
include p

theorem polarization (a b : ι) :
    bridge a * M b + bridge b * M a = 0 := by
  have h := p.combined a b
  rw [add_mul, mul_add, mul_add, p.axis, p.axis, zero_add, add_zero] at h
  exact h

theorem adjoint_entry (a : ι) (i j : Option ι) :
    star (M a i j) = M a j i :=
  congrArg (fun T : Blocks ι A => T j i) (p.adjoint a)

theorem singlet_zero (a : ι) (j : Option ι) : M a none j = 0 := by
  rw [← bridge_triplet a (M a) j, p.axis, Matrix.zero_apply]

theorem own_zero (a : ι) (j : Option ι) : M a (some a) j = 0 := by
  rw [← bridge_singlet a (M a) j, p.axis, Matrix.zero_apply]

theorem own_column (a : ι) (j : Option ι) : M a j (some a) = 0 := by
  rw [← p.adjoint_entry a _ j, p.own_zero, star_zero]

theorem row_skew (a b : ι) (j : Option ι) : M a (some b) j = -M b (some a) j := by
  have e := congrArg (fun T : Blocks ι A => T none j) (p.polarization b a)
  exact eq_neg_of_add_eq_zero_left (by
    simpa only [Matrix.add_apply, bridge_singlet, Matrix.zero_apply] using e)

/-- All four diagonal blocks vanish for a singlet and three triplets. -/
theorem diagonal_zero (a : ι) (j : Option ι) : M a j j = 0 := by
  cases j with
  | none => exact p.singlet_zero a _
  | some b => rw [p.row_skew, p.own_column, neg_zero]

theorem partial_trace (a : ι) : (M a).trace = 0 := by
  simp only [Matrix.trace, diag_apply, p.diagonal_zero, Finset.sum_const_zero]

/-- Pairing against any common external block vanishes, before taking
the trace on the external system. -/
theorem outside_zero (a : ι) (H : A) :
    (M a * Matrix.diagonal (fun _ => H)).trace = 0 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_diagonal, p.diagonal_zero,
    zero_mul, Finset.sum_const_zero]

theorem column_skew (a c : ι) (i : Option ι) :
    M a i (some c) = -M c i (some a) := by
  rw [← p.adjoint_entry a _ i, p.row_skew, star_neg, p.adjoint_entry]

theorem block_skew (a b c : ι) :
    M a (some b) (some c) = -M a (some c) (some b) := by
  rw [p.row_skew a b, p.column_skew b c, p.row_skew c a, neg_neg]

theorem skew_adjoint (a b c : ι) :
    star (M a (some b) (some c)) = -M a (some b) (some c) := by
  rw [p.adjoint_entry, p.block_skew a c b]

end Supported
end Distinctions.Observer.Places
