module

public import Distinctions.Physics.SpeedTensor

@[expose] public section

/-!
# Sharpness of the independent-reader recoil bound in the dynamical model

For a list of prescribed errors, embed any one-qubit measurement into
its specified register. Evaluate it after exponentiation of the *total*
generator. Each local error is optimal over all binary contractions on
that register, with simultaneous equality in the variance bound.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

/-- A concrete embedding of a binary test on the j-th spin. -/
def readerTest (hbar d : ℝ) : (es : List ℝ) → Fin es.length → Qubit → Op (readers hbar d es).basis
  | [], j => Fin.elim0 j
  | _ :: es, j => Fin.cases
      (fun A => A ⊗ₖ (1 : Op (readers hbar d es).basis))
      (fun l A => (1 : Qubit) ⊗ₖ readerTest hbar d es l A) j

theorem readerTest_binary (hbar d : ℝ) (es : List ℝ) (j : Fin es.length)
    {A : Qubit} (ha : Binary A) : Binary (readerTest hbar d es j A) := by
  induction es with
  | nil => exact Fin.elim0 j
  | cons ε es ih =>
    refine Fin.cases ?_ (fun l => ?_) j
    · exact binary_left (κ := (readers hbar d es).basis) ha
    · exact binary_right (ι := Fin 2) (ih l)

def registerOutput (hbar d : ℝ) (es : List ℝ) :=
  evolveState (readers hbar d es).gen (d / hbar) (readers hbar d es).state

theorem registerOutput_density (hbar d : ℝ) (es : List ℝ) : Density (registerOutput hbar d es) :=
  evolveState_density (readers_hermitian hbar d es) (readers_variance hbar d es).1 (d / hbar)

theorem registerOutput_cons {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d) (ε : ℝ) (es : List ℝ) :
    registerOutput hbar d (ε :: es) =
      outputSpin (Real.arcsin (1 - 2 * ε)) ⊗ₖ registerOutput hbar d es := by
  let r := readers hbar d es
  let θ := Real.arcsin (1 - 2 * ε)
  change evolveState (spinGenerator hbar d θ ⊗ₖ (1 : Op r.basis) + (1 : Qubit) ⊗ₖ r.gen)
    (d / hbar) (plusSpin ⊗ₖ r.state) = outputSpin θ ⊗ₖ registerOutput hbar d es
  rw [evolve_product, evolveState, spin_evolution hh hd]
  rfl

theorem reader_input_mean (hbar d : ℝ) (es : List ℝ) (j : Fin es.length)
    {A : Qubit} (ha : Binary A) :
    mean (readers hbar d es).state (readerTest hbar d es j A) = mean plusSpin A := by
  induction es with
  | nil => exact Fin.elim0 j
  | cons ε es ih =>
    let r := readers hbar d es
    refine Fin.cases ?_ (fun l => ?_) j
    · change mean (plusSpin ⊗ₖ r.state) (A ⊗ₖ (1 : Op r.basis)) = _
      rw [mean_tensor_factor plus_density ha.hermitian, (readers_variance hbar d es).1.mean_one, mul_one]
    · change mean (plusSpin ⊗ₖ r.state) ((1 : Qubit) ⊗ₖ readerTest hbar d es l A) = _
      rw [mean_tensor_factor plus_density isHermitian_one, plus_density.mean_one, one_mul]
      exact ih l

theorem reader_output_mean {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d)
    (es : List ℝ) (j : Fin es.length) {A : Qubit} (ha : Binary A) :
    mean (registerOutput hbar d es) (readerTest hbar d es j A) =
      mean (outputSpin (Real.arcsin (1 - 2 * es.get j))) A := by
  induction es with
  | nil => exact Fin.elim0 j
  | cons ε es ih =>
    rw [registerOutput_cons hh hd]
    let ρ := outputSpin (Real.arcsin (1 - 2 * ε))
    have hr : Density ρ := output_density _
    refine Fin.cases ?_ (fun l => ?_) j
    · change mean (ρ ⊗ₖ registerOutput hbar d es) (A ⊗ₖ (1 : Op (readers hbar d es).basis)) =
        mean ρ A
      rw [mean_tensor_factor hr ha.hermitian, (registerOutput_density hbar d es).mean_one, mul_one]
    · change mean (ρ ⊗ₖ registerOutput hbar d es)
        ((1 : Qubit) ⊗ₖ readerTest hbar d es l A) = _
      rw [mean_tensor_factor hr isHermitian_one, hr.mean_one, one_mul]
      exact ih l

/-- All attainable errors for measurements on the chosen spin of the
joint preparation. -/
def readerErrors (hbar d : ℝ) (es : List ℝ) (j : Fin es.length) : Set ℝ :=
  {e | ∃ A : Qubit, Binary A ∧ decisionError (readers hbar d es).state
      (registerOutput hbar d es) (readerTest hbar d es j A) = e}

theorem reader_optimal {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d)
    (es : List ℝ) (j : Fin es.length) (he : es.get j ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsLeast (readerErrors hbar d es j) (es.get j) := by
  obtain ⟨⟨A, ha, hA⟩, hu⟩ := spin_optimal he.1 he.2
  constructor
  · refine ⟨A, ha, ?_⟩
    rw [decisionError, reader_input_mean hbar d es j ha, reader_output_mean hh hd es j ha]
    unfold spinBias at hA
    linarith
  · rintro _ ⟨B, hb, rfl⟩
    have h := hu (show spinBias (Real.arcsin (1 - 2 * es.get j)) B ∈ _ from ⟨B, hb, rfl⟩)
    rw [decisionError, reader_input_mean hbar d es j hb, reader_output_mean hh hd es j hb]
    unfold spinBias at h
    linarith

/-- k = 1 saturation, with a joint density matrix, Hermitian total
generator, optimal local tests on actual evolved states, and exact
variance of the independent-particle kick. -/
theorem independent_saturation {κ : Type} [Fintype κ] [DecidableEq κ] {τ P : Op κ}
    (hτ : Density τ) (hp : P.IsHermitian)
    {hbar d : ℝ} (hh : 0 < hbar) (hd : 0 < d) (es : List ℝ)
    (he : ∀ e ∈ es, e ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let r := readers hbar d es
    Density r.state ∧ r.gen.IsHermitian ∧
    (∀ j : Fin es.length, IsLeast (readerErrors hbar d es j) (es.get j)) ∧
    variance (τ ⊗ₖ r.state) (P ⊗ₖ (1 : Op r.basis) - (1 : Op κ) ⊗ₖ r.gen) - variance τ P =
      hbar ^ 2 / d ^ 2 * (es.map fun e => Real.arcsin (1 - 2 * e) ^ 2).sum := by
  obtain ⟨hr, hv⟩ := readers_variance hbar d es
  refine ⟨hr, readers_hermitian hbar d es,
    fun j => reader_optimal hh hd es j (he _ (List.get_mem _ _)), ?_⟩
  exact (independent_impulse hτ hr hp).trans hv

end Distinctions.Physics
