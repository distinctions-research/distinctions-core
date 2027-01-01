module

public import Distinctions.Physics.Recoil
public import Distinctions.Physics.RecoilSpin
public import Distinctions.Physics.Tensor

@[expose] public section

/-! # Attaining the independent-reader recoil bound
The registers below are actual tensor products. Their total generator
is the sum of the lifted two-level generators.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum Real
open scoped Kronecker ComplexOrder

theorem z_center : (plusSpin * Z).trace = 0 := by
  norm_num [plusSpin, Z, trace, mul_fin_two, Fin.sum_univ_two]

theorem generator_variance (hbar d θ : ℝ) :
    variance plusSpin (spinGenerator hbar d θ) = hbar ^ 2 / d ^ 2 * θ ^ 2 := by
  rw [variance, spin_generator_centered, spinGenerator, smul_mul_assoc, mul_smul_comm,
    Z_reflection.sq, mean_smul, mean_smul, plus_density.mean_one]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem append_variance {ρ : Op ι} (hd : Density ρ) (B : Op ι) (hbar d θ : ℝ) :
    variance (plusSpin ⊗ₖ ρ)
      ((spinGenerator hbar d θ) ⊗ₖ (1 : Op ι) + (1 : Qubit) ⊗ₖ B) =
    hbar ^ 2 / d ^ 2 * θ ^ 2 + variance ρ B := by
  rw [← generator_variance]
  have hz : (plusSpin * spinGenerator hbar d θ).trace = 0 := by
    rw [spinGenerator, mul_smul_comm, trace_smul, z_center, smul_zero]
  simp only [variance, add_mul, mul_add, mean_add, mean, ← mul_kronecker_mul,
    mul_one, one_mul, trace_kronecker, plus_density.normalized, hd.normalized,
    hz, zero_mul, Complex.zero_re, trace_add, Complex.add_re]
  ring

structure SpinRegister where
  basis : Type
  [fin : Fintype basis]
  [dec : DecidableEq basis]
  state : Op basis
  gen : Op basis

attribute [instance] SpinRegister.fin SpinRegister.dec

def SpinRegister.prepend (r : SpinRegister) (A : Qubit) : SpinRegister where
  basis := Fin 2 × r.basis
  state := plusSpin ⊗ₖ r.state
  gen := A ⊗ₖ (1 : Op r.basis) + (1 : Qubit) ⊗ₖ r.gen

def readers (hbar d : ℝ) : List ℝ → SpinRegister
  | [] => { basis := Unit, state := 1, gen := 0 }
  | ε :: es => (readers hbar d es).prepend (spinGenerator hbar d (arcsin (1 - 2 * ε)))

theorem readers_variance (hbar d : ℝ) (es : List ℝ) :
    Density (readers hbar d es).state ∧
    variance (readers hbar d es).state (readers hbar d es).gen =
      hbar ^ 2 / d ^ 2 * (es.map fun ε => arcsin (1 - 2 * ε) ^ 2).sum := by
  induction es with
  | nil =>
    change Density (1 : Op Unit) ∧ variance (1 : Op Unit) 0 = _ * (List.map _ []).sum
    exact ⟨⟨PosSemidef.one, by simp⟩, by simp [variance, mean]⟩
  | cons ε es ih =>
    exact ⟨density_tensor plus_density ih.1, by
      rw [List.map_cons, List.sum_cons, mul_add, ← ih.2]
      exact append_variance ih.1 (readers hbar d es).gen hbar d (arcsin (1 - 2 * ε))⟩

theorem readers_hermitian (hbar d : ℝ) (es : List ℝ) :
    (readers hbar d es).gen.IsHermitian := by
  induction es with
  | nil => exact (isHermitian_zero : (0 : Op Unit).IsHermitian)
  | cons ε es ih =>
    let r := readers hbar d es
    change (spinGenerator hbar d (arcsin (1 - 2 * ε)) ⊗ₖ (1 : Op r.basis) +
      (1 : Qubit) ⊗ₖ r.gen).IsHermitian
    change r.gen.IsHermitian at ih
    simp [IsHermitian, adjoint_tensor, spinGenerator, ih.eq, Z_reflection.hermitian.eq]

/-- Equality for any finite list, paired with the optimal local readout
for each entry. The independent-particle impulse identifies this register
variance with the increased momentum variance. -/
theorem recoil_attained {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d) (es : List ℝ)
    (he : ∀ ε ∈ es, ε ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Density (readers hbar d es).state ∧
    variance (readers hbar d es).state (readers hbar d es).gen =
      hbar ^ 2 / d ^ 2 * (es.map fun ε => arcsin (1 - 2 * ε) ^ 2).sum ∧
    (readers hbar d es).gen.IsHermitian ∧
    ∀ ε ∈ es, let θ := arcsin (1 - 2 * ε)
              translation θ = (diagonal fun i =>
                Complex.exp (↑(-d * (spinGenerator hbar d θ i i).re / hbar) * Complex.I)) ∧
              Density (outputSpin θ) ∧
              IsGreatest {s | ∃ A : Qubit, Binary A ∧ spinBias θ A = s}
                (1 - 2 * ε) :=
  ⟨(readers_variance hbar d es).1, (readers_variance hbar d es).2,
    readers_hermitian hbar d es, fun ε h =>
      ⟨spin_phase hh hd _, output_density _, spin_optimal (he ε h).1 (he ε h).2⟩⟩

/-- Variance conversion in the finite matrix model. Once the impulse
has the stipulated Heisenberg output P ⊗ I − I ⊗ B, independence is enough.
No canonical commutation relation in finite dimensions is assumed. -/
theorem independent_impulse {κ : Type} [Fintype κ] [DecidableEq κ]
    {ρ P : Op ι} {σ B : Op κ} (hr : Density ρ) (hs : Density σ) (hp : P.IsHermitian) :
    variance (ρ ⊗ₖ σ) (P ⊗ₖ (1 : Op κ) - (1 : Op ι) ⊗ₖ B) - variance ρ P =
      variance σ B := by
  have hi : (ρ * P).trace.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    change star (ρ * P).trace = (ρ * P).trace
    rw [← trace_conjTranspose, conjTranspose_mul, hp.eq, hr.psd.isHermitian.eq, trace_mul_comm]
  simp only [variance, mean, mul_sub, sub_mul, ← mul_kronecker_mul, mul_one, one_mul,
    trace_sub, trace_kronecker, hr.normalized, hs.normalized, Complex.sub_re, Complex.mul_re, hi]
  ring

end Distinctions.Physics
