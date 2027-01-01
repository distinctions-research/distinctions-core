module

public import Distinctions.Front.Cone

@[expose] public section

/-!
# Reading a two-mode cone using only mean position

Use active Euclidean coordinates and a drift-subtracted velocity.
Given a nonsilent covector, assume the two possible velocities are
±Bp/‖Bp‖ with probabilities determined by the symbol projections.
An equal mixture of three appropriately chosen covectors then carries the
entire Bloch vector in its mean. The detector needs no preparation label.
This is finite algebra on the limiting velocity law.
-/
noncomputable section
namespace Distinctions.Front.Symbol
open Memory.Bloch FiniteMatrixQuantum Module
open scoped RealInnerProductSpace

variable {P : Type*} [AddCommGroup P] [Module ℝ P] (B : P →ₗ[ℝ] Space)

def direction (p : P) : Space := ‖B p‖⁻¹ • B p

def moment (n : Space) (A : Qubit) : Space :=
  mean A (rho n) • n + mean A (rho (-n)) • (-n)

theorem moment_rho (n v : Space) : moment n (rho v) = ⟪n,v⟫ • n := by
  rw [moment, smul_neg, ← sub_eq_add_neg, ← sub_smul, probability, probability, inner_neg_left]
  congr 1
  ring

def position (p : Fin 3 → P) (A : Qubit) : Space :=
  (1/3 : ℝ) • (∑ i, moment (direction B (p i)) A)

theorem position_rho (p : Fin 3 → P)
    (h : ∀ i, B (p i) = EuclideanSpace.single i 1) (v : Space) :
    position B p (rho v) = (1/3 : ℝ) • v := by
  unfold position
  apply congrArg ((1/3 : ℝ) • ·)
  ext i
  simp only [direction,h,EuclideanSpace.norm_single,norm_one,inv_one,one_smul,
    moment_rho,EuclideanSpace.inner_single_left,map_one,one_mul]
  fin_cases i <;> simp [Fin.sum_univ_three,EuclideanSpace.single_apply]

def ReadsPosition : Prop :=
  ∃ p : Fin 3 → P, (∀ i, B (p i) ≠ 0) ∧
    ∀ A C : Qubit, Density A → Density C → position B p A = position B p C → A = C

theorem position_iff : ReadsPosition B ↔ Separates B := by
  rw [separates_iff_surjective]
  constructor
  · rintro ⟨p,_,he⟩
    by_contra hn
    obtain ⟨v,hv,hne,hv'⟩ := missed_pair B hn
    apply hne
    apply he _ _ (positive _ hv.le) (positive _ (by rw [norm_neg,hv]))
    unfold position
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hv' (p i)
    change mean _ (rho (direction B (p i))) = mean _ (rho (direction B (p i))) at hi
    rw [probability,probability,inner_neg_right] at hi
    have hz : ⟪direction B (p i),v⟫ = 0 := by linarith
    rw [moment_rho,moment_rho,inner_neg_right,hz,neg_zero]
  · intro hs
    choose p hp using fun i : Fin 3 => hs (EuclideanSpace.single i 1)
    refine ⟨p,fun i => ?_,fun A C ha hc he => ?_⟩
    · rw [hp i]
      apply norm_ne_zero_iff.mp
      rw [EuclideanSpace.norm_single,norm_one]
      exact one_ne_zero
    · rw [← rho_vector ha,← rho_vector hc] at he ⊢
      rw [position_rho B p hp, position_rho B p hp] at he
      exact congrArg rho (smul_right_injective Space (by norm_num : (1/3 : ℝ) ≠ 0) he)

theorem position_rank :
    ReadsPosition B ↔ finrank ℝ (P ⧸ LinearMap.ker B) = 3 :=
  (position_iff B).trans (active_rank B)

end Distinctions.Front.Symbol
