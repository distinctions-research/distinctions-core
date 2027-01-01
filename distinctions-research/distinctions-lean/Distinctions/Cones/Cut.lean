module

public import Distinctions.Cones.Chain
public import Distinctions.Physics.BranchTests

@[expose] public section

/-!
# The state produced at a cut crossed once

Condition on the transmitting control in its computational basis. The
receiver includes an arbitrary finite auxiliary system on its own side.
The private target starts independently of that entire side.
-/

noncomputable section
namespace Distinctions.Cones.Cut
open Matrix FiniteMatrixQuantum Physics
open scoped Kronecker ComplexOrder

variable {ν ι : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
  {A : Blocks} {σ : Qubit}

theorem unit_blocks (h : Lift A) (i j : Fin 2) : (A i j)ᴴ * A i j = 1 := by
  have diag {U : Qubit} (hu : DiagonalPhase U) : Uᴴ * U = 1 := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [mul_apply, Fin.sum_univ_two, hu.1, hu.2.1, one_apply,
        mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq,hu.2.2.1,hu.2.2.2]
  have flip {U : Qubit} (hu : FlipPhase U) : Uᴴ * U = 1 := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [mul_apply, Fin.sum_univ_two, hu.1, hu.2.1, one_apply,
        mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq,hu.2.2.1,hu.2.2.2]
  fin_cases i <;> fin_cases j
  · exact diag h.1
  · exact diag h.2.1
  · exact diag h.2.2.1
  · exact flip h.2.2.2

def gate (B : ν → Qubit) : Op (ν × Fin 2) :=
  of fun i j => if i.1 = j.1 then B i.1 i.2 j.2 else 0

theorem gate_unitary {B : ν → Qubit} (h : ∀ i, (B i)ᴴ * B i = 1) :
    (gate B)ᴴ * gate B = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases he : i = j
  · subst j
    simpa [gate, mul_apply, Fintype.sum_prod_type, one_apply, apply_ite, ite_mul,
      mul_ite, Finset.sum_ite_irrel] using congrFun (congrFun (h i) x) y
  · simp [gate, mul_apply, Fintype.sum_prod_type, one_apply, apply_ite, ite_mul,
      mul_ite, Finset.sum_ite_irrel, he, Ne.symm he]

def step (B : ν → Qubit) (ρ : Op ν) (σ : Qubit) :=
  partialTrace (gate B * (ρ ⊗ₖ σ) * (gate B)ᴴ)

theorem step_apply (B : ν → Qubit) (ρ : Op ν) (σ : Qubit) (i j : ν) :
    step B ρ σ i j = ρ i j * (σ * ((B j)ᴴ * B i)).trace := by
  rw [step, partialTrace_apply, ← Matrix.mul_assoc σ, trace_mul_cycle, trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_apply, gate, Fintype.sum_prod_type, of_apply, conjTranspose_apply,
    apply_ite star, star_zero, kroneckerMap_apply, ite_mul, mul_ite,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, zero_mul, mul_zero, diag_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

def out (A : Blocks) (a : Fin 2) (ρ : Op (Fin 2 × ι)) (σ : Qubit) :=
  step (fun i => A a i.1) ρ σ

theorem out_density {ρ : Op (Fin 2 × ι)} (h : Lift A) (a : Fin 2) (hr : Density ρ)
    (hs : Density σ) : Density (out A a ρ σ) := by
  unfold out step
  apply Density.partialTrace
  have hd := density_tensor hr hs
  refine ⟨hd.psd.mul_mul_conjTranspose_same _,?_⟩
  rw [trace_mul_cycle, gate_unitary (fun _ => unit_blocks h a _), Matrix.one_mul,hd.normalized]

end Distinctions.Cones.Cut
