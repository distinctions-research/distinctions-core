module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! C11. Consequences of the collective swap estimate and of the sign representation.
The operator representation, sum-of-squares estimate and measurement interpretation
are premises of these finite statements. See sections 24 through 26D. -/
namespace Distinctions.Recursion.C11.PairSign

/-- In the normalization with no division, zero cross sum needs N ≤ b(b+1). -/
theorem capacity {N b within cross : ℝ} (hn : 0 < N) (hb : 0 < b)
    (hw : 2 * within ≤ N) (hc : cross = 0)
    (hs : N*N-N*b*b ≤ 2*b*(within+cross)) :
    N ≤ b*(b+1) := by
  subst cross
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left hw hb.le, mul_pos hn (sub_pos.mpr h)]

theorem tight {N b within cross : ℝ} (hb : 0 < b)
    (hw : 2 * within ≤ N) (hc : cross = 0) (hN : N=b*(b+1))
    (hs : N*N-N*b*b ≤ 2*b*(within+cross)) :
    2 * within = N := by
  subst cross
  subst N
  apply le_antisymm hw
  by_contra! h
  nlinarith [mul_pos hb (sub_pos.mpr h)]

theorem opposite_overlap {x y : ℝ} (same : x = y) (opposite : x = -y) : x = 0 := by
  linarith

section Probe
variable {H : Type*} [AddCommGroup H]

/-- The two alternatives are ψ and X ψ. The latter has the opposite result
under the same test B because X B X is the whole-pair exchange on ψ. -/
theorem binary_probe (X B : H → H) (v : H)
    (square : Function.Involutive X) (minus : ∀ z, X (-z) = -X z)
    (internal : B v = v) (whole : X (B (X v)) = -v) :
    B v = v ∧ B (X v) = -(X v) := by
  refine ⟨internal, ?_⟩
  have h := congrArg X whole
  rw [square (B (X v)), minus] at h
  exact h

end Probe

/-- The scalar squared norm of the sum of K orthogonal unit vectors cannot vanish. -/
theorem triple_contradiction {K diagonal offdiag : ℝ} (hk : 0 < K)
    (unit : diagonal = K) (orth : offdiag = 0) (sumzero : diagonal + offdiag = 0) :
    False := by linarith

end Distinctions.Recursion.C11.PairSign
#print axioms Distinctions.Recursion.C11.PairSign.capacity
#print axioms Distinctions.Recursion.C11.PairSign.tight
#print axioms Distinctions.Recursion.C11.PairSign.opposite_overlap
#print axioms Distinctions.Recursion.C11.PairSign.binary_probe
#print axioms Distinctions.Recursion.C11.PairSign.triple_contradiction
