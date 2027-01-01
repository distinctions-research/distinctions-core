module

public import Distinctions.Observer.FormationYield

@[expose] public section

/-!
# A limit on reporting bias independent of the shared resource

In the selected census the one-parent effect F has three possible
eigenvalues. R selects the eigenvalue one, and excluded selects zero.
An effect can improve its reporting bias only by gaining mass on R or
losing mass on the excluded sector. The half-weight sector cancels.
-/

noncomputable section
namespace Distinctions.Observer.FormationExchange

open Matrix
open scoped ComplexOrder

def excluded : Op := 1 + R - (2:ℂ) • F

theorem excluded_adjoint : excludedᴴ = excluded := by
  have h : Fᴴ = F := by simp [F,effect]
  simp only [excluded,conjTranspose_sub,conjTranspose_add,conjTranspose_one,
    adjR,h,conjTranspose_smul,star_ofNat]

theorem excluded_projector : excluded * excluded = excluded := by
  have h : F*R = R := (certain R).mpr projection
  have h₂ : F*F = (2:ℂ)⁻¹ • (R+F) := by
    conv_rhs => rw [spectral]
    module
  simp only [excluded,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,
    add_mul,mul_add,one_mul,mul_one,projection,h,odd,h₂]
  module

theorem excluded_zero : excluded * F = 0 := by
  rw [excluded,sub_mul,add_mul,one_mul,odd,smul_mul_assoc,spectral]
  module

private theorem on_sector {P E : Op} (ha : Pᴴ = P) (hp : P * P = P)
    (he : E.PosSemidef) : 0 ≤ (E * P).trace.re := by
  have h := FiniteMatrixQuantum.trace_re_nonneg (he.mul_mul_conjTranspose_same P)
  rw [ha,Matrix.mul_assoc,trace_mul_comm P,Matrix.mul_assoc,hp] at h
  exact h

/-- The two nonnegative terms give the precise gap in the bound. -/
theorem spectral_account (E : Op) (t : ℝ) :
    4 * singleMass E + 2 * (E * excluded).trace.re +
      2 * (((t : ℂ) • (1:Op) - E) * R).trace.re = 2 * mass E + 6 * t := by
  rw [singleMass,mass,excluded,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_add,trace_smul,trace_sub,
    trace_smul,tr_R]
  simp [smul_eq_mul,Complex.mul_re]
  ring

/-- Valid for every positive flag bounded by t times the identity,
including weighted branches of measurements. -/
theorem spectral_bound {E : Op} {t : ℝ} (he : E.PosSemidef)
    (hu : ((t : ℂ) • (1:Op) - E).PosSemidef) :
    4 * singleMass E ≤ 2 * mass E + 6 * t := by
  have hl := on_sector excluded_adjoint excluded_projector he
  have hr := on_sector adjR projection hu
  linarith [spectral_account E t]

theorem spectral_equality {E : Op} {t : ℝ} (he : E.PosSemidef)
    (hu : ((t : ℂ) • (1:Op) - E).PosSemidef) :
    4 * singleMass E = 2 * mass E + 6 * t ↔
      (E * excluded).trace.re = 0 ∧ (((t : ℂ) • (1:Op) - E) * R).trace.re = 0 := by
  have hl := on_sector excluded_adjoint excluded_projector he
  have hr := on_sector adjR projection hu
  have h := spectral_account E t
  constructor
  · intro h'
    constructor <;> linarith
  · rintro ⟨ha,hb⟩
    linarith

end Distinctions.Observer.FormationExchange
