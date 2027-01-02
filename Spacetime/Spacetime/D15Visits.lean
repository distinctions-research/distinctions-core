module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The renewal calculation in the bright operator space.
u i solves the no-success resolvent equation at label i. -/
namespace Honeycomb15.Visits
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

noncomputable def kernel (p u : ι → E) (r : ι → ℝ) (j i : ι) : ℝ :=
  r j * ⟪p j, u i⟫_ℝ

omit [Fintype ι] in
/-- Self-adjointness supplies detailed balance directly, with no
invertibility assumption on the full ambient space. -/
theorem balance (A : E →ₗ[ℝ] E) (p u : ι → E) (r : ι → ℝ)
    (symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (solve : ∀ i, A (u i) = p i) (j i : ι) :
    kernel p u r j i * r i = kernel p u r i j * r j := by
  have h : ⟪p j, u i⟫_ℝ = ⟪p i, u j⟫_ℝ := by
    rw [← solve j, symm, solve i, real_inner_comm]
  unfold kernel
  rw [h]
  ring

/-- H represents the bright identity. The trace of a normalized
one-dimensional prepared state is one. -/
theorem normalized (A : E →ₗ[ℝ] E) (p u : ι → E) (r : ι → ℝ) (H : E)
    (symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (solve : ∀ i, A (u i) = p i)
    (traceOne : ∀ i, ⟪H, p i⟫_ℝ = 1)
    (identity : A H = ∑ j, r j • p j) (i : ι) :
    ∑ j, kernel p u r j i = 1 := by
  calc
    _ = ⟪∑ j, r j • p j, u i⟫_ℝ := by
      simp only [sum_inner, real_inner_smul_left, kernel]
    _ = 1 := by rw [← identity, symm, solve, traceOne]

/-- The stationary rate-weighted first moment of the wait is the
squared norm of the bright identity, its unnormalized trace. -/
theorem stationaryWait (A : E →ₗ[ℝ] E) (p u : ι → E) (r : ι → ℝ) (H : E)
    (inj : Function.Injective A)
    (solve : ∀ i, A (u i) = p i)
    (traceOne : ∀ i, ⟪H, p i⟫_ℝ = 1)
    (identity : A H = ∑ j, r j • p j) :
    (∀ j, ∑ i, kernel p u r j i * r i = r j) ∧
      ∑ i, r i * ⟪H, u i⟫_ℝ = ‖H‖^2 := by
  have s : ∑ i, r i • u i = H := by
    apply inj
    simp only [map_sum, map_smul, solve, identity]
  constructor
  · intro j
    calc
      _ = r j * ⟪p j, ∑ i, r i • u i⟫_ℝ := by
        rw [inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [real_inner_smul_right, kernel]
        ring
      _ = r j := by rw [s, real_inner_comm, traceOne, mul_one]
  · calc
      _ = ⟪H, ∑ i, r i • u i⟫_ℝ := by simp only [inner_sum, real_inner_smul_right]
      _ = _ := by rw [s, real_inner_self_eq_norm_sq]

/-- Resolvent compression identity K = D + DK, including nonuniform
rates in the unsymmetrized column convention. L is the bare
anticommutator and v its solutions at the same right hand sides. -/
theorem compress (L : E →ₗ[ℝ] E) (p u v : ι → E) (r : ι → ℝ)
    (inj : Function.Injective L)
    (bare : ∀ i, L (v i) = p i)
    (full : ∀ i, L (u i) = p i + ∑ j, kernel p u r j i • p j)
    (f i : ι) :
    kernel p u r f i = kernel p v r f i +
      ∑ j, kernel p v r f j * kernel p u r j i := by
  have x : u i = v i + ∑ j, kernel p u r j i • v j := by
    apply inj
    simp only [map_add, map_smul, map_sum, full, bare]
  unfold kernel
  conv_lhs => rw [x]
  rw [inner_add_right, inner_sum, mul_add, Finset.mul_sum]
  apply congrArg (fun t => r f * ⟪p f, v i⟫_ℝ + t)
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [real_inner_smul_right, kernel]
  ring

#print axioms balance
#print axioms normalized
#print axioms stationaryWait
#print axioms compress
end Honeycomb15.Visits
