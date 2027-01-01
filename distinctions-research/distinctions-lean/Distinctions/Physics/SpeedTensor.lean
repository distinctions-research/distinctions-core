module

public import Distinctions.Physics.RecoilCuts

@[expose] public section

/-!
# Evolution of independent systems
The lift of a generator through a tensor factor is a continuous ring
homomorphism. The matrix exponential therefore factors for a sum of
generators on disjoint systems.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem lift_exp (F : Op ι →ₗ[ℂ] Op κ) (h1 : F 1 = 1)
    (hmul : ∀ A B, F (A * B) = F A * F B) (A : Op ι) :
    F (NormedSpace.exp ℝ A) = NormedSpace.exp ℝ (F A) := by
  letI : NormedRing (Op ι) := Matrix.linftyOpNormedRing
  letI : NormedRing (Op κ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Op ι) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℝ (Op κ) := Matrix.linftyOpNormedAlgebra
  let H : Op ι →+* Op κ := {
    toFun := F
    map_one' := h1
    map_mul' := hmul
    map_zero' := map_zero F
    map_add' := map_add F }
  exact NormedSpace.map_exp ℝ H F.continuous_of_finiteDimensional A

theorem evolution_left (G : Op ι) (t : ℝ) :
    evolution (G ⊗ₖ (1 : Op κ)) t = (evolution G t) ⊗ₖ (1 : Op κ) := by
  let F : Op ι →ₗ[ℂ] Op (ι × κ) := {
    toFun A := A ⊗ₖ (1 : Op κ)
    map_add' := fun _ _ => add_kronecker _ _ _
    map_smul' := fun _ _ => smul_kronecker _ _ _ }
  have h1 : F 1 = 1 := one_kronecker_one
  have hm (A B : Op ι) : F (A * B) = F A * F B := by
    change (A * B) ⊗ₖ (1 : Op κ) = (A ⊗ₖ (1 : Op κ)) * (B ⊗ₖ (1 : Op κ))
    rw [← mul_kronecker_mul, one_mul]
  have h := (lift_exp F h1 hm (t • skew G)).symm
  change NormedSpace.exp ℝ ((t • skew G) ⊗ₖ (1 : Op κ)) = _ at h
  rw [smul_kronecker, skew, smul_kronecker] at h
  exact h

theorem evolution_right (K : Op κ) (t : ℝ) :
    evolution ((1 : Op ι) ⊗ₖ K) t = (1 : Op ι) ⊗ₖ (evolution K t) := by
  let F : Op κ →ₗ[ℂ] Op (ι × κ) := {
    toFun A := (1 : Op ι) ⊗ₖ A
    map_add' := fun _ _ => kronecker_add _ _ _
    map_smul' := fun _ _ => kronecker_smul _ _ _ }
  have h1 : F 1 = 1 := one_kronecker_one
  have hm (A B : Op κ) : F (A * B) = F A * F B := by
    change (1 : Op ι) ⊗ₖ (A * B) = ((1 : Op ι) ⊗ₖ A) * ((1 : Op ι) ⊗ₖ B)
    rw [← mul_kronecker_mul, one_mul]
  have h := (lift_exp F h1 hm (t • skew K)).symm
  change NormedSpace.exp ℝ ((1 : Op ι) ⊗ₖ (t • skew K)) = _ at h
  rw [kronecker_smul, skew, kronecker_smul] at h
  exact h

theorem evolution_tensor (G : Op ι) (K : Op κ) (t : ℝ) :
    evolution (G ⊗ₖ (1 : Op κ) + (1 : Op ι) ⊗ₖ K) t = evolution G t ⊗ₖ evolution K t := by
  have h : Commute (G ⊗ₖ (1 : Op κ)) ((1 : Op ι) ⊗ₖ K) := by
    simp only [Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]
  rw [evolution_add h, evolution_left, evolution_right, ← mul_kronecker_mul, mul_one, one_mul]

theorem evolve_product (G ρ : Op ι) (K σ : Op κ) (t : ℝ) :
    evolveState (G ⊗ₖ (1 : Op κ) + (1 : Op ι) ⊗ₖ K) t (ρ ⊗ₖ σ) =
      evolveState G t ρ ⊗ₖ evolveState K t σ := by
  simp only [evolveState, evolution_tensor, adjoint_tensor, ← mul_kronecker_mul]

/-- The diagonal phase certificate for a single reader agrees with
the same exponential used in the general speed limit. -/
theorem spin_evolution {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d) (θ : ℝ) :
    evolution (spinGenerator hbar d θ) (d / hbar) = translation θ := by
  let G := spinGenerator hbar d θ
  let z : Fin 2 → ℂ := fun i => ↑(-d * (G i i).re / hbar) * Complex.I
  have hdg : (d / hbar) • skew G = diagonal z := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [z, G, skew, spinGenerator, Z, diagonal_apply, Complex.smul_re,
        Complex.real_smul] <;> ring
  rw [evolution, hdg, Matrix.exp_diagonal, Pi.exp_def, spin_phase hh hd, Complex.exp_eq_exp_ℂ,
    NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ]

end Distinctions.Physics
