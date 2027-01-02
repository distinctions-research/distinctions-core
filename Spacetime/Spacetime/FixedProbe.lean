module

public import Spacetime.PrivateSlots
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace ExchangeResponse.FixedProbe
open Matrix
open scoped Kronecker

def takeLayers (p q : Bool) (x y : Cell) : Cell :=
  (if p then y.1 else x.1, if q then y.2 else x.2)

def switch (p q : Bool) (z : Basis) : Basis :=
  ((takeLayers p q z.1.1 z.2.1, z.1.2), (takeLayers p q z.2.1 z.1.1, z.2.2))

def U (p q : Bool) : Op := of fun i j => if i = switch p q j then 1 else 0

theorem apply_U (M : Op) (p q : Bool) (x y : Basis) :
    (M * U p q) x y = M x (switch p q y) := by
  simp only [Matrix.mul_apply, U, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem comp_U (p q r t : Bool) : U p q * U r t = U (p ^^ r) (q ^^ t) := by
  ext i j
  rw [apply_U]
  cases p <;> cases q <;> cases r <;> cases t <;> rfl

/-- Keep private slots through multiplication. Trace them only on this product. -/
theorem contraction (A B : Local) (p q : Bool) :
    trace ((A ⊗ₖ B) * U p q) =
    ∑ x : Cell, ∑ y : Cell, reduceSite A x (takeLayers p q x y) *
      reduceSite B y (takeLayers p q y x) := by
  rw [Matrix.trace, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [diag_apply, apply_U, switch, kronecker_apply, reduceSite, Finset.sum_mul,
    Finset.mul_sum]
  simp only [Fintype.sum_prod_type (α₁ := Cell) (α₂ := Cell)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem reduce_one (x y : Cell) :
    reduceSite 1 x y = if x = y then 16 else 0 := by
  simp only [reduceSite, Matrix.one_apply, Prod.mk.injEq, and_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Cell]
  split <;> norm_num

private theorem diag_sum (A : Local) : (∑ x, reduceSite A x x) = trace A := by
  rw [Matrix.trace, Fintype.sum_prod_type (α₁ := Cell) (α₂ := Cell)]
  rfl

private theorem single (A : Local) (p q : Bool) :
    trace ((A ⊗ₖ (1 : Local)) * U p q) =
      trace A * (if p then 1 else 4) * (if q then 1 else 4) * 16 := by
  rw [contraction, ← diag_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases p <;> cases q <;>
    simp [reduce_one, takeLayers, Fintype.sum_prod_type, Cell] <;> ring

theorem mixed (p q : Bool) : trace ((localR ⊗ₖ localS) * U p q) -
    trace ((localS ⊗ₖ localS) * U p q) = (if p && q then 48 else 0) := by
  rw [contraction, contraction, ← Finset.sum_sub_distrib]
  simp only [reduce_R, reduce_S, ← Finset.sum_sub_distrib, ← sub_mul]
  cases p <;> cases q <;>
    norm_num [Cell, takeLayers, Fintype.sum_prod_type, excitation, pair, Fin.sum_univ_succ]

def ports (A : Local) : Op := (A ⊗ₖ (1 : Local)) + ((1 : Local) ⊗ₖ localS)

theorem ports_traces :
    trace (ports localR) = trace (ports localS) ∧
    trace (ports localR ^ 2) = trace (ports localS ^ 2) ∧
    trace (ports localR ^ 3) = trace (ports localS ^ 3) := by
  have h := same_local_moments 1
  have k := same_local_moments 2
  have l := same_local_moments 3
  simp only [pow_succ, pow_zero, one_mul] at h k l
  simp only [ports, pow_succ, pow_zero, one_mul, add_mul, mul_add, ← mul_kronecker_mul,
    mul_one, trace_add, trace_kronecker, h, k, l, and_self]

theorem ports_U (p q : Bool) :
    trace (ports localR * U p q) = trace (ports localS * U p q) := by
  have h := same_local_moments 1
  simp only [pow_one] at h
  simp only [ports, add_mul, trace_add, single, h]

theorem ports_sq_U (p q : Bool) :
    trace (ports localR ^ 2 * U p q) - trace (ports localS ^ 2 * U p q) =
      (if p && q then 96 else 0) := by
  have h := same_local_moments 2
  rw [pow_two, pow_two] at h
  simp only [ports, pow_two, add_mul, mul_add, ← mul_kronecker_mul, mul_one, one_mul,
    trace_add, single, h]
  have hm := mixed p q
  by_cases hq : (p && q) = true <;> simp only [hq, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
    linear_combination 2 * hm

/-- Joint rate J and independent layer rates a and b. U false false is the identity. -/
def bulk (J a b : ℂ) : Op :=
  (J + a + b) • U false false - J • U true true - a • U true false - b • U false true

def K (A : Local) (J a b s : ℂ) := s • ports A + bulk J a b

theorem bulk_tests (J a b : ℂ) :
    trace (ports localR * bulk J a b) = trace (ports localS * bulk J a b) ∧
    trace (ports localR * bulk J a b ^ 2) = trace (ports localS * bulk J a b ^ 2) ∧
    trace (ports localR ^ 2 * bulk J a b) - trace (ports localS ^ 2 * bulk J a b) =
      -96 * J := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [bulk, mul_sub, Matrix.mul_smul, trace_sub, trace_smul, ports_U]
  · simp only [bulk, pow_two, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, comp_U,
      trace_sub, trace_smul, ports_U]
  · have h (p q : Bool) := sub_eq_iff_eq_add.mp (ports_sq_U p q)
    simp only [bulk, mul_sub, Matrix.mul_smul, trace_sub, trace_smul, h, smul_eq_mul,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    ring

section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem second (A B : Matrix I I ℂ) (s : ℂ) :
    trace ((s • A + B) ^ 2) =
    s^2 * trace (A^2) + 2*s * trace (A * B) + trace (B^2) := by
  simp only [pow_two, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, trace_add,
    trace_smul, smul_eq_mul, trace_mul_comm B A]
  ring

theorem third (A B : Matrix I I ℂ) (s : ℂ) :
    trace ((s • A + B) ^ 3) =
    s^3 * trace (A^3) + 3*s^2 * trace (A^2 * B) + 3*s * trace (A * B^2) + trace (B^3) := by
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul,
    trace_add, trace_smul, smul_eq_mul]
  rw [trace_mul_cycle B A A, trace_mul_cycle A B A,
    trace_mul_cycle B B A, trace_mul_cycle B A B, trace_mul_cycle B B A, Matrix.mul_assoc A B B]
  ring
end

/-- Raw moments on the 4^8 dimensional space. No averaging over a reused ancilla. -/
theorem moments (J a b s : ℂ) :
    trace (K localR J a b s) = trace (K localS J a b s) ∧
    trace (K localR J a b s ^ 2) = trace (K localS J a b s ^ 2) ∧
    trace (K localR J a b s ^ 3) - trace (K localS J a b s ^ 3) = -288 * J * s^2 := by
  obtain ⟨ht, h2, h3⟩ := ports_traces
  obtain ⟨h, hh, hm⟩ := bulk_tests J a b
  unfold K
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_add, trace_add, trace_smul, trace_smul, ht]
  · rw [second, second, h2, h]
  · rw [third, third, h3, hh, sub_eq_iff_eq_add.mp hm]
    ring

/-- Normalized third moment and the cubic coefficient in the exponential series. -/
theorem fixed_S (J a b s : ℂ) :
    let Δ := (trace (K localR J a b s ^ 3) - trace (K localS J a b s ^ 3)) /
      (Fintype.card Basis : ℂ)
    Δ = -9*J*s^2/2048 ∧ Δ / (Nat.factorial 3 : ℂ) = -3*J*s^2/4096 := by
  dsimp only
  rw [(moments J a b s).2.2]
  norm_num [Basis, Site, Cell, Nat.factorial]
  constructor <;> ring

/-- The two full banks have equal dimension. A stationary isometry sending
the whole first bank into the second cannot commute with any generator
having the indicated compressions, whatever the cross terms. -/
theorem no_exact_transfer (J a b s : ℂ) (hJ : J ≠ 0) (hs : s ≠ 0)
    (C D W V T : Op)
    (hu : (fromBlocks 0 W V T)ᴴ * fromBlocks 0 W V T = 1)
    (hc : fromBlocks (K localR J a b s) C D (K localS J a b s) * fromBlocks 0 W V T =
      fromBlocks 0 W V T * fromBlocks (K localR J a b s) C D (K localS J a b s)) : False := by
  obtain ⟨ht, hv, _⟩ := ExactTransfer.complete_swap hu
  rw [ht] at hc
  have eq := ExactTransfer.power_trace_eq (ExactTransfer.intertwine hc) hv 3
  have diff := (moments J a b s).2.2
  rw [eq, sub_self] at diff
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hJ) (pow_ne_zero 2 hs)) diff.symm

end ExchangeResponse.FixedProbe
