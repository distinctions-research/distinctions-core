module

public import Distinctions.Front.Tomography
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The two-mode characteristic cone

A real scalar drift and three real Pauli coefficients suffice. The
drift-subtracted determinant descends to the active quotient, where
tomography identifies the spatial norm with a Euclidean norm on three
coordinates. This is the principal symbol, without a spacetime model.
-/
noncomputable section
namespace Distinctions.Front.Symbol
open Memory.Bloch FiniteMatrixQuantum Matrix
open scoped RealInnerProductSpace

def spin (v : Space) : Qubit := v 0 • X + v 1 • Y + v 2 • Z
def hamiltonian (a : ℝ) (v : Space) : Qubit := a • (1:Qubit) + spin v

theorem characteristic (ω a : ℝ) (v : Space) :
    det (ω • (1:Qubit) - hamiltonian a v) = (((ω-a)^2 - ‖v‖^2 : ℝ) : ℂ) := by
  rw [← real_inner_self_eq_norm_sq]
  apply Complex.ext <;>
    simp [pow_two,det_fin_two,hamiltonian,spin,X,Y,Z,one_apply,Complex.smul_re,Complex.smul_im,
      PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply] <;> ring

theorem roots (ω a : ℝ) (v : Space) :
    det (ω • (1:Qubit) - hamiltonian a v) = 0 ↔ ω = a + ‖v‖ ∨ ω = a - ‖v‖ := by
  rw [characteristic, Complex.ofReal_eq_zero, sq_sub_sq, mul_eq_zero]
  constructor
  · rintro (h|h)
    · right; linarith
    · left; linarith
  · rintro (rfl|rfl)
    · right; ring
    · left; ring

theorem complementary (n : Space) : rho n + rho (-n) = 1 := by
  rw [pauli,pauli]
  simp only [PiLp.neg_apply,neg_smul]
  module

theorem decomposition (a : ℝ) (v : Space) (hv : v ≠ 0) :
    let n := ‖v‖⁻¹ • v
    hamiltonian a v = (a + ‖v‖) • rho n + (a - ‖v‖) • rho (-n) := by
  intro n
  have he : ‖v‖ • spin n = spin v := by
    simp only [n,spin,PiLp.smul_apply,smul_eq_mul,smul_add,smul_smul,← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_mul]
  have hp : rho n = (1/2 : ℝ) • ((1:Qubit) + spin n) := by
    rw [pauli, spin, ← add_assoc, ← add_assoc]
  have hm : rho (-n) = (1:Qubit) - rho n := by
    rw [← complementary n,add_sub_cancel_left]
  rw [hamiltonian, ← he, hm, hp]
  module

/-- The positive-direction effect used in the tomography theorem is
indeed the normalized eigenprojection of the two-mode symbol. -/
theorem eigenprojector (a : ℝ) (v : Space) (hv : v ≠ 0) :
    let n := ‖v‖⁻¹ • v
    Density (rho n) ∧ rho n * rho n = rho n ∧
      hamiltonian a v * rho n = (a + ‖v‖) • rho n := by
  intro n
  have hn : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hp := projection n hn
  refine ⟨positive _ hn.le,hp,?_⟩
  have hs : rho (-n) * rho n = 0 := by
    have he := congrArg (fun m : Qubit => m * rho n) (complementary n)
    dsimp only at he
    rw [add_mul, hp, one_mul] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  have he := decomposition a v hv
  change hamiltonian a v = (a+‖v‖) • rho n + (a-‖v‖) • rho (-n) at he
  rw [he, add_mul, smul_mul_assoc, smul_mul_assoc, hp, hs, smul_zero, add_zero]

variable {P : Type*} [AddCommGroup P] [Module ℝ P] (B : P →ₗ[ℝ] Space)

theorem active_characteristic (h : Separates B) (drift : P →ₗ[ℝ] ℝ) (ω : ℝ) (p : P) :
    det (ω • (1:Qubit) - hamiltonian (drift p) (B p)) =
      (((ω - drift p)^2 - ‖activeEquiv B h (Submodule.Quotient.mk p)‖^2 : ℝ) : ℂ) := by
  rw [characteristic]
  rfl

end Distinctions.Front.Symbol
