module

public import Distinctions.Physics.Swaps

@[expose] public section

/-!
# One gate, two directions (Signals and cones, §§2–3)

Compute the numerical-radius coefficient for the ordered target blocks
(Z,Z,I,X). The optimizations quantify over every mixed target qubit.
-/

noncomputable section
namespace Distinctions.Cones
open Matrix FiniteMatrixQuantum Physics
open scoped ComplexOrder

abbrev Blocks := Fin 2 → Fin 2 → Qubit

def directional : Blocks := fun a b => if a = 0 then Z else if b = 0 then 1 else X

def backwards (A : Blocks) : Blocks := fun i j => A j i

def difference (A : Blocks) : Qubit :=
  (A 0 0)ᴴ * A 0 1 - (A 1 0)ᴴ * A 1 1

def coefficient (A : Blocks) (σ : Qubit) : ℝ := ‖(σ * difference A).trace‖ / 2

def values (A : Blocks) := {r | ∃ σ, Density σ ∧ coefficient A σ = r}

def controlled (A : Blocks) : Op ((Fin 2 × Fin 2) × Fin 2) :=
  of fun i j => if i.1 = j.1 then A i.1.1 i.1.2 i.2 j.2 else 0

theorem controlled_reflection (A : Blocks) (h : ∀ i j, Reflection (A i j)) :
    Reflection (controlled A) := by
  constructor
  · ext ⟨i,x⟩ ⟨j,y⟩
    by_cases he : i = j
    · subst j
      simpa [controlled] using congrFun (congrFun (h i.1 i.2).hermitian.eq x) y
    · simp [controlled, he, Ne.symm he]
  · ext ⟨i,x⟩ ⟨j,y⟩
    by_cases he : i = j
    · subst j
      simpa [controlled, mul_apply, Fintype.sum_prod_type, one_apply] using
        congrFun (congrFun (h i.1 i.2).sq x) y
    · simp [controlled, he, mul_apply, Fintype.sum_prod_type, one_apply]

theorem involution : Reflection (controlled directional) := by
  apply controlled_reflection
  intro i j
  unfold directional
  split
  · exact Z_reflection
  split
  · exact identity_reflection
  · exact X_reflection

theorem forward_difference : difference directional = 1 - X := by
  simp [difference, directional, Z_reflection.hermitian.eq, Z_reflection.sq]

theorem backward_difference : difference (backwards directional) = Z - Complex.I • Y := by
  simp [difference, backwards, directional, Z_reflection.hermitian.eq, ZX]

private theorem real_trace {σ A : Qubit} (h : Density σ) (ha : A.IsHermitian) :
    (σ * A).trace = (mean σ A : ℂ) := by
  have hz : star (σ * A).trace = (σ * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, ha.eq, h.psd.isHermitian.eq, trace_mul_comm]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hz)

def zeroState : Qubit := !![1,0;0,0]

theorem zero_density : Density zeroState := by
  constructor
  · have he : zeroStateᴴ * zeroState = zeroState := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [zeroState, mul_apply, Fin.sum_univ_two]
    exact he ▸ posSemidef_conjTranspose_mul_self zeroState
  · simp [trace, Fin.sum_univ_two, zeroState]

def minusState : Qubit := !![1/2, -1/2; -1/2, 1/2]

theorem minus_density : Density minusState := by
  constructor
  · have he : minusStateᴴ * minusState = minusState := by
      ext i j
      have htwo : (starRingEnd ℂ) 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
      fin_cases i <;> fin_cases j <;> norm_num [minusState, mul_apply, Fin.sum_univ_two, htwo]
    exact he ▸ posSemidef_conjTranspose_mul_self minusState
  · norm_num [trace, Fin.sum_univ_two, minusState]

theorem forward_formula {σ : Qubit} (h : Density σ) :
    coefficient directional σ = |1 - mean σ X| / 2 := by
  rw [coefficient, forward_difference, mul_sub, mul_one, trace_sub, h.normalized,
    real_trace h X_reflection.hermitian, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem backward_formula {σ : Qubit} (h : Density σ) :
    coefficient (backwards directional) σ ^ 2 = (mean σ Z ^ 2 + mean σ Y ^ 2) / 4 := by
  rw [coefficient, backward_difference, mul_sub, mul_smul_comm, trace_sub, trace_smul,
    real_trace h Z_reflection.hermitian, real_trace h Y_reflection.hermitian, smul_eq_mul,
    div_pow, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem forward_exact : IsGreatest (values directional) 1 := by
  constructor
  · refine ⟨minusState, minus_density, ?_⟩
    rw [forward_formula minus_density]
    norm_num [mean, trace, Fin.sum_univ_two, minusState, X, mul_fin_two]
  · rintro _ ⟨σ, h, rfl⟩
    have ht := mean_sq_le h X_reflection.hermitian
    rw [X_reflection.sq, h.mean_one] at ht
    rw [forward_formula h, div_le_iff₀ (by norm_num : (0:ℝ) < 2), abs_le]
    constructor <;> nlinarith

theorem backward_exact : IsGreatest (values (backwards directional)) (1/2) := by
  have hyz : Y * Z = -(Z * Y) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Z, mul_fin_two]
  constructor
  · refine ⟨zeroState, zero_density, ?_⟩
    rw [coefficient, backward_difference]
    norm_num [zeroState, Z, Y, trace, Fin.sum_univ_two, mul_fin_two]
  · rintro _ ⟨σ, h, rfl⟩
    nlinarith [backward_formula h, complementarity h Y_reflection Z_reflection hyz]

end Distinctions.Cones
