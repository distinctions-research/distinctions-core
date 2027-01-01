module

public import Distinctions.Physics.BranchBias
public import Distinctions.Physics.SpeedHelstrom

@[expose] public section

/-! # Theorem 5 in marginal trace distances -/

noncomputable section
namespace Distinctions.Physics.Branches
open Matrix FiniteMatrixQuantum
open scoped ComplexOrder

variable {ι μ : Type} [Fintype ι] [Fintype μ] {F : Vectors ι} {E : Vectors μ}

/-- Conditional pure state of one fragment, presented as an outer product. -/
def state (F : Vectors ι) (i : Fin 2) : Op ι :=
  of fun a b => F a i * star (F b i)

theorem state_density (h : UnitCols F) (i : Fin 2) : Density (state F i) := by
  let v : Matrix ι Unit ℂ := of fun a _ => F a i
  have hv : state F i = v * vᴴ := by ext a b; simp [state,v,mul_apply]
  rw [hv]
  refine ⟨posSemidef_self_mul_conjTranspose v, ?_⟩
  rw [trace_mul_comm]
  simpa [trace,v,mul_apply] using h i

theorem state_mean (F : Vectors ι) (i : Fin 2) (B : Op ι) :
    mean (state F i) B = ((Fᴴ * B * F) i i).re := by
  unfold mean
  congr 1
  simp only [trace, diag_apply, state, of_apply, mul_apply, Finset.sum_mul, conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable [DecidableEq ι] [DecidableEq μ]

def distance (h : UnitCols F) := traceDistance (state_density h 0) (state_density h 1)

theorem distance_optimal (h : UnitCols F) : IsGreatest (biases F) (distance h) := by
  constructor
  · obtain ⟨B,hb,he⟩ := trace_test (state_density h 0) (state_density h 1)
    rw [state_mean, state_mean] at he
    exact ⟨B,reflection_binary hb,he⟩
  · rintro _ ⟨B,hb,rfl⟩
    have he := trace_bound (state_density h 0) (state_density h 1) hb
    rw [state_mean, state_mean] at he
    exact he

theorem distance_eq (h : UnitCols F) : distance h = Real.sqrt (1 - overlap F ^ 2) :=
  (distance_optimal h).unique (optimal_bias h)

theorem trace_threshold (hf : UnitCols F) (he : UnitCols E) :
    Density (joint F E) ∧
    IsGreatest (scores (partialTrace (joint F E)))
      (2 * max 1 (Real.sqrt (1 + distance hf ^ 2 - distance he ^ 2))) ∧
    ((∃ s ∈ scores (partialTrace (joint F E)), 2 < s) ↔ distance he < distance hf) :=
  operational_threshold hf he (distance_optimal hf) (distance_optimal he)

end Distinctions.Physics.Branches
