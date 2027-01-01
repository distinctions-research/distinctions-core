module

public import Distinctions.Core.FiniteMatrixQuantum

@[expose] public section

/-!
# A reversible two-qubit reader

A controlled bit flip from the first qubit to a blank second qubit copies
the two classical labels into both marginals. For a general input, both
marginals lose the off-diagonal entries, while the joint state retains them.
This regression test covers the gate mechanism only. It does not construct
a `Registration` or assert that this gate copies arbitrary states.
-/

noncomputable section

namespace Distinctions.Memory.ReaderExample

open Distinctions.FiniteMatrixQuantum Matrix
open scoped ComplexOrder

abbrev Bit := Fin 2
abbrev PairOp := Op (Bit × Bit)

/-- Basis projectors. The blank is `label 0`. -/
def label (b : Bit) : Qubit := diagonal fun i => if i = b then 1 else 0

theorem label_density (b : Bit) : Density (label b) := by
  constructor
  · apply PosSemidef.diagonal
    intro i
    by_cases h : i = b <;> simp [h]
  · simp [label, trace_diagonal]

theorem label_rank (b : Bit) : (label b).rank = 1 := by
  classical
  rw [label, rank_diagonal]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨b, by simp⟩, fun i => ?_⟩
  apply Subtype.ext
  simpa using i.property

/-- The reader exchanges 10 with 11 while fixing 00 and 01. -/
def flip (p : Bit × Bit) : Bit × Bit :=
  (p.1, if p.1 = p.2 then 0 else 1)

@[simp] theorem flip_flip (p : Bit × Bit) : flip (flip p) = p := by
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [flip]

def permutation : Equiv.Perm (Bit × Bit) := ⟨flip, flip, flip_flip, flip_flip⟩

def gate (M : PairOp) : PairOp := M.submatrix flip flip

@[simp] theorem gate_gate (M : PairOp) : gate (gate M) = M := by
  ext p q
  simp [gate]

theorem gate_density {M : PairOp} (h : Density M) : Density (gate M) :=
  ⟨h.psd.submatrix flip, (Equiv.sum_comp permutation fun p => M p p).trans h.normalized⟩

/-- A pointer initialized in the zero label. -/
def prepare (ρ : Qubit) : PairOp :=
  Matrix.of fun p q => ρ p.1 q.1 * label 0 p.2 q.2

def pointer (M : PairOp) : Qubit := partialTrace (M.submatrix Prod.swap Prod.swap)

@[simp] theorem prepare_residual (ρ : Qubit) : partialTrace (prepare ρ) = ρ := by
  ext i j
  simp [prepare, label, Fin.sum_univ_two]

theorem prepare_pointer (ρ : Qubit) : pointer (prepare ρ) = ρ.trace • label 0 := by
  ext i j
  simp [pointer, prepare, trace, add_mul]

theorem prepare_density {ρ : Qubit} (h : Density ρ) : Density (prepare ρ) := by
  constructor
  · let E : Matrix (Bit × Bit) Bit ℂ :=
      Matrix.of fun p i => if p.2 = 0 then (if i = p.1 then 1 else 0) else 0
    have he : prepare ρ = E * ρ * Eᴴ := by
      ext ⟨i,k⟩ ⟨j,l⟩
      fin_cases k <;> fin_cases l <;> simp [prepare, label, E, Matrix.mul_apply]
    rw [he]
    exact h.psd.mul_mul_conjTranspose_same E
  · rw [← trace_partialTrace, prepare_residual, h.normalized]

/-- The output of the reader, including both qubits. -/
def record (ρ : Qubit) : PairOp := gate (prepare ρ)

theorem record_density {ρ : Qubit} (h : Density ρ) : Density (record ρ) :=
  gate_density (prepare_density h)

/-- The full matrix is supported on the correlated subspace, and
the original coherence appears as the joint 00,11 matrix entry. -/
theorem record_entry (ρ : Qubit) (i k j l : Bit) :
    record ρ (i,k) (j,l) = if i = k ∧ j = l then ρ i j else 0 := by
  by_cases h : i = k <;> by_cases g : j = l <;>
    simp [record, gate, prepare, label, flip, h, g]

@[simp] theorem record_correlated (ρ : Qubit) (i j : Bit) :
    record ρ (i,i) (j,j) = ρ i j := by
  simp [record_entry]

/-- Tracing out either subsystem removes exactly the off-diagonal entries. -/
theorem record_residual (ρ : Qubit) :
    partialTrace (record ρ) = diagonal ρ.diag := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [record_entry, Fin.sum_univ_two, diagonal_apply]

theorem record_pointer (ρ : Qubit) :
    pointer (record ρ) = diagonal ρ.diag := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pointer, record_entry, Fin.sum_univ_two, diagonal_apply]

theorem diagonal_density {ρ : Qubit} (h : Density ρ) : Density (diagonal ρ.diag) := by
  rw [← record_residual]
  exact (record_density h).partialTrace

/-- The two basis states survive the reader and leave distinguishable pointers. -/
theorem read_label (b : Bit) : partialTrace (record (label b)) = label b ∧
    pointer (record (label b)) = label b := by
  simp [record_residual, record_pointer, label]

theorem distinguishable :
    partialTrace (record (label 0)) ≠ partialTrace (record (label 1)) ∧
    pointer (record (label 0)) ≠ pointer (record (label 1)) := by
  rw [(read_label 0).1, (read_label 0).2, (read_label 1).1, (read_label 1).2]
  have h : label 0 ≠ label 1 := by
    intro he
    simpa [label] using congrArg (fun M : Qubit => M 0 0) he
  exact ⟨h,h⟩

/-- Applying the inverse recovers even the off-diagonal input entries and
resets the pointer to its rank-one blank. -/
theorem unrecord {ρ : Qubit} (h : Density ρ) :
    gate (record ρ) = prepare ρ ∧ partialTrace (gate (record ρ)) = ρ ∧
    pointer (gate (record ρ)) = label 0 := by
  simp [record, prepare_pointer, h.normalized]

/-- Equal superposition in the reader basis. -/
def plus : Qubit := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem plus_density : Density plus := by
  have ht : (starRingEnd ℂ) 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  have hp : plusᴴ * plus = plus := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [plus, Matrix.mul_apply, Fin.sum_univ_two, ht]
  exact ⟨hp ▸ posSemidef_conjTranspose_mul_self plus, by norm_num [plus, trace]⟩

/-- The coherence is invisible locally, visible jointly, and recovered locally
after the inverse gate. All four expressions use the same positive input. -/
theorem coherence_test :
    partialTrace (record plus) 0 1 = 0 ∧ pointer (record plus) 0 1 = 0 ∧
    record plus (0,0) (1,1) = 1 / 2 ∧
    partialTrace (gate (record plus)) 0 1 = 1 / 2 := by
  rw [(unrecord plus_density).2.1, record_residual, record_pointer, record_correlated]
  simp [plus]

end Distinctions.Memory.ReaderExample

