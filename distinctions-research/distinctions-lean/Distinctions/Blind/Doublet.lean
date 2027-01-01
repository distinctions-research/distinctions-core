module

public import Distinctions.Blind.Fiber

@[expose] public section

/-!
# A noncommuting pair selects the doublet

For binary readers, two one-wing returns with different orders even
up to global phase are possible in a prescribed marginal fiber exactly
at the maximally mixed marginal. This is an algebraic permission test.
Physical availability of all these controls is a separate requirement.
-/
noncomputable section
namespace Distinctions.Blind
open Matrix FiniteMatrixQuantum

/-- The traceless data, with no self-adjointness requirement. -/
def axis (A : Qubit) : Fin 3 → ℂ := ![A 0 0 - A 1 1,A 0 1,A 1 0]

theorem commute_iff (A B : Qubit) : A * B = B * A ↔
    ∀ i j : Fin 3, axis A i * axis B j = axis B i * axis A j := by
  constructor
  · intro h i j
    have ha := congrArg (fun M : Qubit => M 0 0) h
    have hb := congrArg (fun M : Qubit => M 0 1) h
    have hc := congrArg (fun M : Qubit => M 1 0) h
    simp only [Matrix.mul_apply,Fin.sum_univ_two] at ha hb hc
    fin_cases i <;> fin_cases j <;> simp [axis] <;>
      first | ring1 | linear_combination ha | linear_combination -ha |
        linear_combination hb | linear_combination -hb |
        linear_combination hc | linear_combination -hc
  · intro h
    have ha := h 1 2
    have hb := h 0 1
    have hc := h 0 2
    simp [axis] at ha hb hc
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination ha
    · linear_combination hb
    · linear_combination -hc
    · linear_combination -ha

theorem abelian {A B C : Qubit} (hb : A * B = B * A) (hc : A * C = C * A)
    (hn : ∃ k, axis A k ≠ 0) : B * C = C * B := by
  obtain ⟨k,hk⟩ := hn
  rw [commute_iff] at hb hc ⊢
  intro i j
  apply mul_left_cancel₀ hk
  linear_combination axis B i * hc k j - axis B j * hc k i - axis C k * hb i j

def mixed : Qubit := (1/2:ℂ) • 1

theorem zero_axis {A : Qubit} (ht : trace A = 1) (h : ∀ k, axis A k = 0) :
    A = mixed := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp [axis] at h₀ h₁ h₂
  rw [trace_fin_two] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixed,h₁,h₂,one_apply]
  · linear_combination (ht + h₀) / 2
  · linear_combination (ht - h₀) / 2

theorem forces_mixed {ρ U V : Qubit} (ht : ρ.trace = 1)
    (hu : Local ρ U) (hv : Local ρ V) (hn : U * V ≠ V * U) :
    ρ = mixed := by
  apply zero_axis ht
  intro k
  by_contra hk
  exact hn (abelian hu.2.symm hv.2.symm ⟨k,hk⟩)

def twist : Qubit := !![1,0; 0,Complex.I]

theorem twist_unitary : twistᴴ * twist = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twist,mul_apply,Fin.sum_univ_two,one_apply,Complex.star_def]

theorem order_visible : ¬ ∃ z : ℂ, X * twist = z • (twist * X) := by
  rintro ⟨z,h⟩
  have a := congrArg (fun M : Qubit => M 0 1) h
  have b := congrArg (fun M : Qubit => M 1 0) h
  simp [X,twist,mul_apply,Fin.sum_univ_two] at a b
  rw [← a,Complex.I_mul_I] at b
  norm_num at b

theorem mixed_local {U : Qubit} (hu : Uᴴ * U = 1) : Local mixed U :=
  ⟨hu, by rw [mixed,Matrix.mul_smul, Matrix.smul_mul, mul_one,one_mul]⟩

theorem noncommuting_iff {ρ : Qubit} (ht : ρ.trace = 1) :
    (∃ U V : Qubit, Local ρ U ∧ Local ρ V ∧ ¬ ∃ z : ℂ, U * V = z • (V * U)) ↔
      ρ = mixed := by
  constructor
  · rintro ⟨U,V,hu,hv,h⟩
    exact forces_mixed ht hu hv (fun he => h ⟨1,by rw [one_smul,he]⟩)
  · rintro rfl
    exact ⟨X,twist,mixed_local (by rw [X_reflection.hermitian.eq,X_reflection.sq]),
      mixed_local twist_unitary,order_visible⟩

end Distinctions.Blind
