module

public import Distinctions.Observer.TransferEnergy
public import Distinctions.Observer.TransferRank

@[expose] public section

/-!
# A carrier already at trace

One unitary takes the fresh bit and the occupied carrier as its inputs.
The two values of y label alternative outcomes on the same outgoing
wire. Discarding it leaves two possible channels on
the carrier. Unitarity forces the sum of their outputs on the identity
to be twice the identity. In odd dimension every sharp reading of the
carrier therefore incurs a nonzero error.
-/

noncomputable section
namespace Distinctions.Observer.Transfer

open Matrix Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def blocks (U : Box (Bool × I)) (x y : Bool) : Box I :=
  Matrix.of fun i j => U (y,i) (x,j)

/-- A column of a block unitary is a complete Kraus family. -/
theorem complete_blocks {U : Box (Bool × I)} (h : Uᴴ * U = 1) (x : Bool) :
    Complete (blocks U x) := by
  unfold Complete
  ext i j
  have q := congrArg (fun M : Box (Bool × I) => M (x,i) (x,j)) h
  simpa [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,blocks,Matrix.one_apply]
    using q

theorem balanced_blocks {U : Box (Bool × I)} (h : U * Uᴴ = 1) :
    output (blocks U false) + output (blocks U true) = 1 + 1 := by
  have row (y : Bool) : ∑ x, blocks U x y * (blocks U x y)ᴴ = 1 := by
    ext i j
    have q := congrArg (fun M : Box (Bool × I) => M (y,i) (y,j)) h
    simpa [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,blocks,Matrix.one_apply]
      using q
  have e := congrArg₂ (· + ·) (row false) (row true)
  simp only [Fintype.sum_bool] at e
  simp only [output,Fintype.sum_bool]
  rw [← e]
  abel

/-- Read false on P and true on its orthogonal complement.
The error difference is fixed even when the two weights are nonzero. -/
theorem error_difference {U : Box (Bool × I)} (h : Uᴴ * U = 1)
    {P : Box I} (hp : Sharp P) :
    weight (blocks U false) (1-P) - weight (blocks U true) P =
      (Fintype.card I : ℝ) - 2 * P.rank := by
  have h₀ := total_weight (complete_blocks h false)
  have h₁ := balanced_blocks (mul_eq_one_comm.mp h)
  rw [rank_projector hp.twice,← h₀]
  unfold weight
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re, sub_sub, ← Complex.add_re,
    ← trace_add, ← Matrix.mul_add, h₁, Matrix.mul_add, Matrix.mul_one, trace_add,
    Complex.add_re,two_mul]

/-- A sharp test needs at least this much total error mass. Divide by
twice the carrier dimension for equal priors and normalized trace. -/
theorem rank_obstruction {U : Box (Bool × I)} (h : Uᴴ * U = 1)
    {P : Box I} (hp : Sharp P) :
    |(Fintype.card I : ℝ) - 2 * P.rank| ≤
      weight (blocks U false) (1-P) + weight (blocks U true) P := by
  rw [← error_difference h hp]
  have hl := weight_pos (blocks U false) hp.other
  have hr := weight_pos (blocks U true) hp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem odd_error {U : Box (Bool × I)} (h : Uᴴ * U = 1)
    {P : Box I} (hp : Sharp P) (ho : Odd (Fintype.card I)) :
    1 ≤ weight (blocks U false) (1-P) + weight (blocks U true) P := by
  refine le_trans ?_ (rank_obstruction h hp)
  obtain ⟨k,hk⟩ := ho
  rcases le_or_gt P.rank k with hl|hr
  · apply le_trans _ (le_abs_self _)
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + 2 * P.rank ≤ Fintype.card I by omega))
  · apply le_trans _ (neg_le_abs _)
    rw [neg_sub]
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + Fintype.card I ≤ 2 * P.rank by omega))

theorem even_dimension {U : Box (Bool × I)} (h : Uᴴ * U = 1)
    {P : Box I} (hp : Sharp P)
    (h₀ : weight (blocks U false) (1-P) = 0)
    (h₁ : weight (blocks U true) P = 0) :
    Fintype.card I = 2 * P.rank ∧ Even (Fintype.card I) := by
  have he := error_difference h hp
  rw [h₀,h₁,sub_zero] at he
  have ht : Fintype.card I = 2 * P.rank := by exact_mod_cast sub_eq_zero.mp he.symm
  exact ⟨ht, P.rank, ht.trans (two_mul _)⟩

end Distinctions.Observer.Transfer
