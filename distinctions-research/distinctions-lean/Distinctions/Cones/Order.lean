module

public import Distinctions.Physics.Tensor
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact order test for a qubit source

Signals_and_cones.md §1. The last tensor factor is the source. The other
sites are grouped on the left, with independent preparations built by
`Family.tensor`. A family of receiver tests specifies the accessible site.
Throughout, an output difference means different expectations of an
accessible Hermitian test. The criterion holds for any matrix V. With
a unitary V the outputs are density matrices, as proved below.
-/

noncomputable section

namespace Distinctions.Cones.Order

open Matrix FiniteMatrixQuantum Physics
open scoped Kronecker ComplexOrder

variable {ι κ : Type}

def atom (i j : ι) [DecidableEq ι] : Op ι :=
  Matrix.of fun u v => if u = i ∧ v = j then 1 else 0

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A tomographically complete family of states. It suffices to separate
matrix units. No entangled probes are needed at a tensor step. -/
structure Family (ι : Type) [Fintype ι] [DecidableEq ι] where
  allowed : Op ι → Prop
  density : ∀ ρ, allowed ρ → Density ρ
  spans : ∀ L : Op ι →ₗ[ℂ] ℂ, (∀ ρ, allowed ρ → L ρ = 0) → ∀ i j, L (atom i j) = 0

theorem Family.separates (P : Family ι) {A B : Op ι}
    (h : ∀ ρ, P.allowed ρ → (ρ * A).trace = (ρ * B).trace) : A = B := by
  let L : Op ι →ₗ[ℂ] ℂ :=
    { toFun := fun ρ => (ρ * (A - B)).trace
      map_add' := by intros; simp [add_mul]
      map_smul' := by intros; simp [smul_mul_assoc] }
  have hl : ∀ ρ, P.allowed ρ → L ρ = 0 := by
    intro ρ hρ
    simp [L, mul_sub, h ρ hρ]
  ext i j
  have he := P.spans L hl j i
  simpa [L, trace, Matrix.mul_apply, atom, ite_and, sub_eq_zero] using he

def Family.tensor (P : Family ι) (Q : Family κ) : Family (ι × κ) where
  allowed T := ∃ ρ σ, P.allowed ρ ∧ Q.allowed σ ∧ T = ρ ⊗ₖ σ
  density := by
    rintro _ ⟨ρ, σ, hρ, hσ, rfl⟩
    exact density_tensor (P.density _ hρ) (Q.density _ hσ)
  spans := by
    rintro L h ⟨i, u⟩ ⟨j, v⟩
    have he : atom (i, u) (j, v) = atom i j ⊗ₖ atom u v := by
      ext ⟨a, b⟩ ⟨c, d⟩
      by_cases ha : a = i <;> by_cases hb : b = u <;>
        by_cases hc : c = j <;> by_cases hd : d = v <;> simp [atom, ha, hb, hc, hd]
    rw [he]
    let M : Op ι →ₗ[ℂ] ℂ :=
      { toFun := fun ρ => L (ρ ⊗ₖ atom u v)
        map_add' := by intros; simp [add_kronecker]
        map_smul' := by intros; simp [smul_kronecker] }
    refine P.spans M ?_ i j
    intro ρ hρ
    let N : Op κ →ₗ[ℂ] ℂ :=
      { toFun := fun σ => L (ρ ⊗ₖ σ)
        map_add' := by intros; simp [kronecker_add]
        map_smul' := by intros; simp [kronecker_smul] }
    exact Q.spans N (fun σ hσ => h _ ⟨ρ, σ, hρ, hσ, rfl⟩) u v

def proj (A : Qubit) : Qubit := (1 / 2 : ℂ) • (1 + A)

private theorem proj_density {A : Qubit} (ha : Reflection A) (ht : A.trace = 0) :
    Density (proj A) := by
  have h : (proj A)ᴴ * proj A = proj A := by
    simp only [proj, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      ha.hermitian.eq, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, ha.sq]
    ext i j
    simp
    ring
  refine ⟨h ▸ posSemidef_conjTranspose_mul_self (proj A), ?_⟩
  norm_num [proj, trace_add, ht, trace_one, smul_eq_mul]

/-- Every qubit matrix is a complex linear combination of four pure
states, the two poles of Z and the positive X and Y eigenstates. -/
def four : Family (Fin 2) where
  allowed ρ := ρ = proj X ∨ ρ = proj Y ∨ ρ = proj Z ∨ ρ = proj (-Z)
  density := by
    rintro ρ (rfl | rfl | rfl | rfl)
    · exact proj_density X_reflection (by simp [trace, X, Fin.sum_univ_two])
    · exact proj_density Y_reflection (by simp [trace, Y, Fin.sum_univ_two])
    · exact proj_density Z_reflection (by simp [trace, Z, Fin.sum_univ_two])
    · exact proj_density (A := -Z)
        ⟨Z_reflection.hermitian.neg, by rw [neg_mul_neg, Z_reflection.sq]⟩
        (by simp [trace, Z, Fin.sum_univ_two])
  spans := by
    intro L h i j
    have hX := h _ (Or.inl rfl)
    have hY := h _ (Or.inr (Or.inl rfl))
    have hZ := h _ (Or.inr (Or.inr (Or.inl rfl)))
    have hn := h _ (Or.inr (Or.inr (Or.inr rfl)))
    suffices ∀ B : Qubit, L B = 0 from this _
    intro B
    let a := B 0 1 + B 1 0
    let b := Complex.I * (B 0 1 - B 1 0)
    have he : B = a • proj X + b • proj Y +
        (B 0 0 - (a + b)/2) • proj Z + (B 1 1 - (a + b)/2) • proj (-Z) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [a, b, proj, X, Y, Z, Matrix.one_apply] <;>
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    rw [he]
    simp [hX, hY, hZ, hn]

/-- The unrestricted qubit family includes all four probes. -/
def qubit : Family (Fin 2) where
  allowed := Density
  density _ h := h
  spans L h := four.spans L (fun ρ hρ => h ρ (four.density ρ hρ))

/-- A tensor factor at the source. -/
def localOp (R : Qubit) : Op (ι × Fin 2) := (1 : Op ι) ⊗ₖ R

/-- A qubit commutant needs just two tests, X and Z. -/
theorem factor {H : Op (ι × Fin 2)}
    (hx : H * localOp X = localOp X * H) (hz : H * localOp Z = localOp Z * H) :
    ∃ K : Op ι, H = K ⊗ₖ (1 : Qubit) := by
  refine ⟨Matrix.of fun i j => H (i, 0) (j, 0), ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  have hd := congrArg (fun M : Op (ι × Fin 2) => M (i, 1) (j, 0)) hx
  have h := congrArg (fun M : Op (ι × Fin 2) => M (i, a) (j, b)) hz
  simp [localOp, X, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, ite_mul, mul_ite] at hd
  fin_cases a <;> fin_cases b <;>
    simp [localOp, Z, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ite_mul, mul_ite, hd] at h ⊢
  · apply (mul_eq_zero.mp (show (2 : ℂ) * H (i, 0) (j, 1) = 0 by
      rw [two_mul, add_eq_zero_iff_eq_neg]; exact h.symm)).resolve_left two_ne_zero
  · apply (mul_eq_zero.mp (show (2 : ℂ) * H (i, 1) (j, 0) = 0 by
      rw [two_mul, add_eq_zero_iff_eq_neg]; exact h)).resolve_left two_ne_zero

def IsUnitary (R : Qubit) : Prop := Rᴴ * R = 1 ∧ R * Rᴴ = 1

def pull (V : Op (ι × Fin 2)) (A : Op ι) := Vᴴ * (A ⊗ₖ (1 : Qubit)) * V

def reading (V : Op (ι × Fin 2)) (A ρ : Op ι) (σ : Qubit) :=
  ((ρ ⊗ₖ σ) * pull V A).trace

theorem local_last (V : Op (ι × Fin 2)) (A : Op ι)
    {R : Qubit} (hR : IsUnitary R) :
    pull (localOp R * V) A = pull V A := by
  have he : (localOp R)ᴴ * (A ⊗ₖ (1 : Qubit)) * localOp R = A ⊗ₖ (1 : Qubit) := by
    simp only [localOp, adjoint_tensor, conjTranspose_one, ← mul_kronecker_mul,
      one_mul, mul_one, hR.1]
  calc
    _ = Vᴴ * ((localOp R)ᴴ * (A ⊗ₖ (1 : Qubit)) * localOp R) * V := by
      simp only [pull, conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [he, pull]

theorem local_first (V : Op (ι × Fin 2)) (A ρ : Op ι) (σ R : Qubit) :
    reading (V * localOp R) A ρ σ = reading V A ρ (R * σ * Rᴴ) := by
  have he : pull (V * localOp R) A = (localOp R)ᴴ * pull V A * localOp R := by
    simp only [pull, conjTranspose_mul, Matrix.mul_assoc]
  rw [reading, reading, he, ← Matrix.mul_assoc, trace_mul_cycle]
  simp only [localOp, adjoint_tensor, conjTranspose_one, ← Matrix.mul_assoc,
    ← mul_kronecker_mul, one_mul, mul_one]

omit [DecidableEq ι] in
private theorem trace_local (T : Op (ι × κ)) (A : Op ι) :
    (partialTrace T * A).trace = (T * (A ⊗ₖ (1 : Op κ))).trace := by
  simp [trace, mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- First site receiver, last site source, any number of other sites
represented by κ. For two sites take κ = Unit. -/
abbrev Joint (κ : Type) := Op ((Fin 2 × κ) × Fin 2)

def receiver (A : Qubit) : Op (Fin 2 × κ) := A ⊗ₖ (1 : Op κ)

def output (V : Joint κ) (ρ : Op (Fin 2 × κ)) (σ : Qubit) : Qubit :=
  partialTrace (partialTrace (V * (ρ ⊗ₖ σ) * Vᴴ))

theorem output_trace (V : Joint κ) (ρ : Op (Fin 2 × κ)) (σ A : Qubit) :
    (A * output V ρ σ).trace = reading V (receiver A) ρ σ := by
  rw [trace_mul_comm, output, trace_local, trace_local, reading, receiver, pull,
    Matrix.mul_assoc V, Matrix.mul_assoc V, trace_mul_comm V]
  simp only [Matrix.mul_assoc]

theorem output_eq_iff {U V : Joint κ} {ρ : Op (Fin 2 × κ)} {σ τ : Qubit} :
    output U ρ σ = output V ρ τ ↔
      ∀ A : Qubit, A.IsHermitian →
        reading U (receiver A) ρ σ = reading V (receiver A) ρ τ := by
  constructor
  · intro he A _
    rw [← output_trace, ← output_trace, he]
  · intro h
    refine qubit.separates ?_
    intro A hA
    rw [output_trace, output_trace]
    exact h A (qubit.density A hA).psd.isHermitian

/-- Conjugating the prepared source state gives the same output as
inserting the source gate first. -/
theorem output_first (V : Joint κ) (ρ : Op (Fin 2 × κ)) (σ R : Qubit) :
    output (V * localOp R) ρ σ = output V ρ (R * σ * Rᴴ) :=
  output_eq_iff.mpr fun _ _ => local_first _ _ _ _ _

/-- A source unitary after the joint gate is invisible to the receiver. -/
theorem output_last (V : Joint κ) (ρ : Op (Fin 2 × κ)) (σ : Qubit)
    {R : Qubit} (hR : IsUnitary R) :
    output (localOp R * V) ρ σ = output V ρ σ := by
  apply output_eq_iff.mpr
  intro A _
  rw [reading, local_last V _ hR, reading]

variable (P : Family (Fin 2 × κ)) (V : Joint κ)

/-- The other sites have a single common preparation in the two trials. -/
def Signal : Prop :=
  ∃ ρ σ τ, P.allowed ρ ∧ Density σ ∧ Density τ ∧ output V ρ σ ≠ output V ρ τ

def OrderEffect : Prop :=
  ∃ ρ σ R, P.allowed ρ ∧ Density σ ∧ IsUnitary R ∧
    output (V * localOp R) ρ σ ≠ output (localOp R * V) ρ σ

def Noncommuting : Prop :=
  ∃ A B : Qubit, A.IsHermitian ∧ B.IsHermitian ∧
    pull V (receiver A) * localOp B ≠ localOp B * pull V (receiver A)

theorem order_to_signal (h : OrderEffect P V) : Signal P V := by
  obtain ⟨ρ, σ, R, hρ, hσ, hR, he⟩ := h
  rw [output_first, output_last V ρ σ hR] at he
  refine ⟨ρ, R * σ * Rᴴ, σ, hρ, ⟨hσ.psd.mul_mul_conjTranspose_same R, ?_⟩, hσ, he⟩
  rw [trace_mul_cycle, hR.1, one_mul, hσ.normalized]

theorem signal_to_noncommuting (h : Signal P V) : Noncommuting V := by
  obtain ⟨ρ, σ, τ, _, hσ, hτ, he⟩ := h
  by_contra hnone
  apply he
  apply output_eq_iff.mpr
  intro A ha
  have comm (B : Qubit) (hb : B.IsHermitian) :
      pull V (receiver A) * localOp B = localOp B * pull V (receiver A) := by
    by_contra hn
    exact hnone ⟨A, B, ha, hb, hn⟩
  obtain ⟨K, hK⟩ := factor (comm X X_reflection.hermitian) (comm Z Z_reflection.hermitian)
  simp only [reading, hK, ← mul_kronecker_mul, mul_one, trace_kronecker,
    hσ.normalized, hτ.normalized]

private theorem commutes_of_agreement {A R : Qubit} (ha : A.IsHermitian)
    (hr : Reflection R) (h : ∀ ρ σ, P.allowed ρ → four.allowed σ →
      output (V * localOp R) ρ σ = output (localOp R * V) ρ σ) :
    pull V (receiver A) * localOp R = localOp R * pull V (receiver A) := by
  have hu : IsUnitary R := by simp only [IsUnitary, hr.hermitian.eq, hr.sq, and_self]
  have he : pull (V * localOp R) (receiver A) = pull V (receiver A) := by
    apply (P.tensor four).separates
    rintro _ ⟨ρ, σ, hρ, hσ, rfl⟩
    have ho := h ρ σ hρ hσ
    rw [output_last V ρ σ hu] at ho
    exact output_eq_iff.mp ho A ha
  have hl : Reflection (localOp R : Joint κ) := reflection_tensor identity_reflection hr
  have hc : pull (V * localOp R) (receiver A) =
      localOp R * pull V (receiver A) * localOp R := by
    simp only [pull, conjTranspose_mul, hl.hermitian.eq, Matrix.mul_assoc]
  rw [hc] at he
  have he' := congrArg (fun M : Joint κ => M * localOp R) he
  simpa only [Matrix.mul_assoc, hl.sq, mul_one] using he'.symm

/-- Source tomography can use just four preparations, and only X or Z
is needed to witness the order effect. A product of copies of `four`
can also be used for P. -/
theorem pauli_witness (h : Noncommuting V) :
    ∃ ρ σ R, P.allowed ρ ∧ four.allowed σ ∧ (R = X ∨ R = Z) ∧
      output (V * localOp R) ρ σ ≠ output (localOp R * V) ρ σ := by
  obtain ⟨A, B, ha, _, hn⟩ := h
  by_contra hnone
  have comm (R : Qubit) (hr : Reflection R) (hr' : R = X ∨ R = Z) :=
    commutes_of_agreement P V ha hr (fun ρ σ hρ hσ => by
      by_contra he
      exact hnone ⟨ρ, σ, R, hρ, hσ, hr', he⟩)
  obtain ⟨K, he⟩ := factor (comm X X_reflection (Or.inl rfl)) (comm Z Z_reflection (Or.inr rfl))
  apply hn
  simp only [he, localOp, ← mul_kronecker_mul, one_mul, mul_one]

theorem noncommuting_to_order (h : Noncommuting V) : OrderEffect P V := by
  obtain ⟨ρ, σ, R, hρ, hσ, hr, he⟩ := pauli_witness P V h
  have href : Reflection R := hr.elim (fun h => h.symm ▸ X_reflection)
    (fun h => h.symm ▸ Z_reflection)
  have hu : IsUnitary R := by simp only [IsUnitary, href.hermitian.eq, href.sq, and_self]
  exact ⟨ρ, σ, R, hρ, four.density _ hσ, hu, he⟩

theorem order_test : (Signal P V ↔ OrderEffect P V) ∧ (OrderEffect P V ↔ Noncommuting V) :=
  ⟨⟨fun h => noncommuting_to_order P V (signal_to_noncommuting P V h), order_to_signal P V⟩,
    ⟨fun h => signal_to_noncommuting P V (order_to_signal P V h), noncommuting_to_order P V⟩⟩


/-- Empty spectator register for the two-site case. -/
def emptyRegister : Family Unit where
  allowed ρ := ρ = 1
  density := by
    rintro _ rfl
    exact ⟨PosSemidef.one, by simp [trace_one]⟩
  spans := by
    intro L h i j
    have he : atom i j = (1 : Op Unit) := by
      ext a b
      simp [atom, Matrix.one_apply]
    rw [he]
    exact h _ rfl

/-- Use `Q = emptyRegister` for two qubits. Each application of
`qubit.tensor` adds an independently prepared qubit. The receiver itself
is independently prepared as well. -/
theorem product_order_test (Q : Family κ) :
    (Signal (qubit.tensor Q) V ↔ OrderEffect (qubit.tensor Q) V) ∧
    (OrderEffect (qubit.tensor Q) V ↔ Noncommuting V) :=
  order_test _ _

theorem output_density (hV : Vᴴ * V = 1) {ρ : Op (Fin 2 × κ)} {σ : Qubit}
    (hρ : Density ρ) (hσ : Density σ) : Density (output V ρ σ) := by
  have hd := density_tensor hρ hσ
  apply Density.partialTrace
  apply Density.partialTrace
  refine ⟨hd.psd.mul_mul_conjTranspose_same V, ?_⟩
  rw [trace_mul_cycle, hV, one_mul, hd.normalized]

/-- If even one complete preparation family yields no signal, each
pulled-back receiver observable acts as identity on the source. -/
theorem no_signal_factor (hn : ¬Signal P V) {A : Qubit} (ha : A.IsHermitian) :
    ∃ K : Op (Fin 2 × κ), pull V (receiver A) = K ⊗ₖ (1 : Qubit) := by
  have comm (R : Qubit) (hr : Reflection R) :
      pull V (receiver A) * localOp R = localOp R * pull V (receiver A) := by
    by_contra he
    exact hn (order_to_signal P V (noncommuting_to_order P V ⟨A, R, ha, hr.hermitian, he⟩))
  exact factor (comm X X_reflection) (comm Z Z_reflection)

/-- The receiver output without any product constraint on the input. -/
def reduced (ρ : Joint κ) : Qubit :=
  partialTrace (partialTrace (V * ρ * Vᴴ))

private theorem reduced_trace (ρ : Joint κ) (A : Qubit) :
    (A * reduced V ρ).trace = (ρ * pull V (receiver A)).trace := by
  rw [trace_mul_comm, reduced, trace_local, trace_local, receiver, pull,
    Matrix.mul_assoc V, Matrix.mul_assoc V, trace_mul_comm V]
  simp only [Matrix.mul_assoc]

variable {ι' : Type} [Fintype ι']

private theorem local_complete (R : ι' → Qubit) (hr : ∑ i, (R i)ᴴ * R i = 1) :
    (∑ i, (localOp (R i) : Joint κ)ᴴ * localOp (R i)) = 1 := by
  calc
    _ = (1 : Op (Fin 2 × κ)) ⊗ₖ (∑ i, (R i)ᴴ * R i) := by
      simp only [localOp, adjoint_tensor, ← mul_kronecker_mul, conjTranspose_one, one_mul]
      ext ⟨a, i⟩ ⟨b, j⟩
      simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
    _ = _ := by rw [hr, one_kronecker_one]

/-- No product-input signal implies immunity to arbitrary trace-preserving
source interventions in Kraus form, even on correlated inputs. -/
theorem no_signal_channel (hn : ¬Signal P V) (R : ι' → Qubit)
    (hr : ∑ i, (R i)ᴴ * R i = 1) (ρ : Joint κ) :
    reduced V (∑ i, localOp (R i) * ρ * (localOp (R i))ᴴ) = reduced V ρ := by
  apply qubit.separates
  intro A hA
  obtain ⟨K, he⟩ := no_signal_factor P V hn (qubit.density _ hA).psd.isHermitian
  rw [reduced_trace, reduced_trace, he, Finset.sum_mul, trace_sum]
  let H := K ⊗ₖ (1 : Qubit)
  have hc (i : ι') : H * localOp (R i) = localOp (R i) * H := by
    simp only [H, localOp, ← mul_kronecker_mul, one_mul, mul_one]
  calc
    _ = ∑ i, (ρ * ((localOp (R i))ᴴ * localOp (R i)) * H).trace := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (localOp (R i) * ρ * (localOp (R i))ᴴ * H).trace = _
      rw [Matrix.mul_assoc (localOp (R i)) ρ, Matrix.mul_assoc (localOp (R i)),
        trace_mul_comm (localOp (R i))]
      simp only [Matrix.mul_assoc, hc i]
    _ = _ := by
      rw [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, local_complete R hr, mul_one]

end Distinctions.Cones.Order
