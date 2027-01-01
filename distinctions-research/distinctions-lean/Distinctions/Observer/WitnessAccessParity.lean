module

public import Distinctions.Observer.WitnessAccess

@[expose] public section

/-!
# Two reductions in the abstract renewal model

The extra parity signs follow by taking adjoints on a self-adjoint line.
Likewise additivity suffices to transport the negative of a generator.
-/

namespace Distinctions.Observer.WitnessAccess.Model

variable {ι κ A R : Type}
variable [Zero A] [Mul A] [Add A] [Sub A] [Neg A]
variable [Mul R] [Add R] [Sub R] [Neg R] [Zero R]

/-- The three block alternatives suffice on a line of observables. -/
theorem no_observable_line (N : Model ι κ A R) {i a : ι} {b j : κ}
    (hia : i ≠ a) (hbj : b ≠ j) {Y : A} (hy : Y ≠ 0) (self : N.adj Y = Y)
    (blocks : ∀ H, N.Span H → N.Sharp H → Block H Y) : False := by
  have regu : Regular A := by
    constructor
    · intro x
      apply N.cancel (x * 0)
      rw [← N.mul_add, N.add_zero, N.add_zero]
    · intro x hx
      apply N.half
      exact ((congrArg (x + ·) hx).trans (N.add_neg x)).trans (N.add_zero 0).symm
  apply N.no_residual_line regu hia hbj hy blocks
  intro H span sharp
  rcases blocks H span sharp with anti | pos | neg
  · exact Or.inr anti
  · have h := congrArg N.adj pos
    rw [N.reverse, self, sharp.1] at h
    exact Or.inl (pos.trans h.symm)
  · have h := congrArg N.adj neg
    rw [N.reverse, N.adj_neg, self, sharp.1] at h
    exact Or.inl (neg.trans h.symm)

/-- A single nonvanishing mixed response identifies every axis
under equivariance for the matched Jordan products. -/
theorem axis_from_response (N : Model ι ι A R)
    {F : A → A} {i a b : ι}
    (other : ∃ t : ι, t ≠ i)
    (add : ∀ x y, F (x+y) = F x + F y)
    (jor : ∀ t X, N.adj X = X →
      F (N.U t t * X + X * N.U t t) = N.U t t * F X + F X * N.U t t)
    (adj_add : ∀ x y, N.adj (x+y) = N.adj x + N.adj y)
    (signal : N.tr (F (N.G i) * N.U a b) ≠ 0) : Third i a b := by
  apply N.parity_from_jordan other add _ jor adj_add signal
  have zero : F 0 = 0 := by
    apply N.cancel (F 0)
    rw [← add, N.add_zero, N.add_zero]
  apply N.cancel (F (N.G i))
  rw [← add, N.add_neg, zero, N.add_neg]

end Distinctions.Observer.WitnessAccess.Model
