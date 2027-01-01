module

public import Distinctions.Observer.WitnessDephase
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Dephasing on a compact space of preparations

Encode a real four-by-four density matrix by eight times its entries,
with the sup metric. This scaling makes the sixteen terms in a sharp
expectation difference cost at most twice the distance in total.
-/

namespace Distinctions.Observer.Witness.Example
open Matrix
noncomputable section

abbrev Entries := Fin 4 → Fin 4 → ℝ

def decode (x : Entries) : M := Matrix.of fun i j => x i j / 8

theorem decode_continuous : Continuous decode := by
  apply continuous_matrix
  intro i j
  exact ((continuous_apply j).comp (continuous_apply i)).div_const 8

theorem closed_densities : IsClosed {x : Entries | State (decode x)} := by
  have h := decode_continuous
  have p : IsClosed {x : Entries | ∀ v : Fin 4 → ℝ, 0 ≤ star v ⬝ᵥ (decode x *ᵥ v)} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const
      (continuous_const.matrix_dotProduct (h.matrix_mulVec continuous_const))
  exact ((isClosed_eq h.matrix_conjTranspose h).inter p).inter
    (isClosed_eq h.matrix_trace continuous_const)

/-- Test positivity on the sum and difference of two basis vectors. -/
theorem state_entry {R : M} (h : State R) (i j : Fin 4) : |R i j| ≤ 1 := by
  let e (k : Fin 4) : Fin 4 → ℝ := Pi.single k 1
  have entry (p q : Fin 4) : e p ⬝ᵥ (R *ᵥ e q) = R p q := by
    rw [show e q = Pi.single q 1 from rfl, mulVec_single_one, show e p = Pi.single p 1 from rfl,
      single_dotProduct, one_mul, transpose_apply]
  have diag (k : Fin 4) : 0 ≤ R k k := by
    simpa only [star_trivial, entry] using h.1.2 (e k)
  have bound (k : Fin 4) : R k k ≤ 1 := by
    rw [← h.2]
    exact Finset.single_le_sum (f := fun l => R l l) (fun l _ => diag l) (Finset.mem_univ k)
  have symm : R j i = R i j := by
    simpa using congrArg (fun S : M => S i j) h.1.1.eq
  have plus := h.1.2 (e i + e j)
  have minus := h.1.2 (e i - e j)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, entry, symm] at plus minus
  exact abs_le.mpr ⟨by linarith [bound i, bound j], by linarith [bound i, bound j]⟩

/-- Every real density is represented exactly once. -/
abbrev X := {x : Entries // State (decode x)}

instance compactPreparations : CompactSpace X := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Entries) 8).of_isClosed_subset closed_densities
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 8)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 8)).mpr
  intro j
  rw [Real.norm_eq_abs]
  have b : |x i j / 8| ≤ 1 := state_entry hx i j
  rwa [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8), div_le_iff₀ (by norm_num : (0:ℝ) < 8),
    one_mul] at b

def ρ (x : X) : M := decode x.val

theorem decode_scaled (R : M) : decode (fun i j => 8 * R i j) = R := by
  ext i j
  change 8 * R i j / 8 = R i j
  ring

def encode (R : M) (h : State R) : X :=
  ⟨fun i j => 8 * R i j, by rwa [decode_scaled]⟩

theorem encoded (R : M) (h : State R) : ρ (encode R h) = R :=
  decode_scaled R

theorem faithful : Function.Injective ρ := by
  intro x y h
  apply Subtype.ext
  funext i j
  have e : x.val i j / 8 = y.val i j / 8 := congrArg (fun S : M => S i j) h
  linarith

def T (x : X) : X := encode (erase (ρ x)) (preserves _ x.property)

theorem transition (x : X) : ρ (T x) = erase (ρ x) := encoded _ _

theorem erased_entry (x : X) (i j : Fin 4) :
    (T x).val i j = if C i i = C j j then x.val i j else 0 := by
  have e : C = diagonal ![1,1,-1,-1] := by
    ext p q
    fin_cases p <;> fin_cases q <;> norm_num [C, Matrix.diagonal_apply]
  change 8 * (erase (ρ x) i j) = _
  rw [erase, e, smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    diagonal_apply_eq, diagonal_apply_eq]
  change 8 * ((2:ℝ)⁻¹ * (x.val i j / 8 +
      ![1,1,-1,-1] i * (x.val i j / 8) * ![1,1,-1,-1] j)) = _
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

/-- Discarding selected coordinates contracts the sup metric. -/
theorem erase_contraction : LipschitzWith 1 T := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  rw [erased_entry, erased_entry]
  split
  · exact (dist_le_pi_dist _ _ _).trans (dist_le_pi_dist _ _ _)
  · rw [dist_self]
    exact dist_nonneg

/-- Every row of a symmetric involution has squared length one. -/
theorem sharp_entry {Z : M} (z : Sharp Z) (i j : Fin 4) : |Z i j| ≤ 1 := by
  have sym (k : Fin 4) : Z k i = Z i k := by
    simpa using congrArg (fun S : M => S i k) z.sym.eq
  have row : ∑ k, Z i k * Z i k = 1 := by
    have e : (Z * Z) i i = (1 : M) i i := congrArg (fun S : M => S i i) z.sq
    simpa only [Matrix.mul_apply, sym, Matrix.one_apply_eq] using e
  have sq : Z i j * Z i j ≤ 1 := by
    rw [← row]
    exact Finset.single_le_sum (f := fun k => Z i k * Z i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (Z i j + 1)], by nlinarith [sq_nonneg (Z i j - 1)]⟩


theorem sharp_distance (x y : X) (Z : M) (z : Sharp Z) :
    (ρ x * Z).trace - (ρ y * Z).trace ≤ 2 * dist x y := by
  have each (i j : Fin 4) : (ρ x - ρ y) i j * Z j i ≤ dist x y / 8 := by
    have bound : dist (x.val i j) (y.val i j) ≤ dist x y :=
      (dist_le_pi_dist _ _ _).trans (dist_le_pi_dist x.val y.val i)
    rw [Real.dist_eq] at bound
    have small : |(ρ x - ρ y) i j| ≤ dist x y / 8 := by
      change |x.val i j / 8 - y.val i j / 8| ≤ _
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]
      exact div_le_div_of_nonneg_right bound (by norm_num)
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sharp_entry z j i)).trans small
  rw [← trace_sub, ← sub_mul]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  calc
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, dist x y / 8 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
    _ = _ := by
      norm_num
      ring

/-- A nonsymmetric test gives the same readings as its symmetric part. -/
theorem symmetric_reading (Y : M) :
    ∃ Z : M, Z.IsHermitian ∧ ∀ R : M, State R → (R * Z).trace = (R * Y).trace := by
  refine ⟨(2:ℝ)⁻¹ • (Y + Yᴴ), ?_, ?_⟩
  · show ((2:ℝ)⁻¹ • (Y + Yᴴ))ᴴ = _
    rw [conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  · intro R h
    have e : (R * Yᴴ).trace = (R * Y).trace := by
      rw [trace_mul_comm, ← show (R * Y)ᴴ = Yᴴ * R by rw [conjTranspose_mul, h.1.1.eq],
        trace_conjTranspose, star_trivial]
    rw [Matrix.mul_smul, mul_add, trace_smul, trace_add, e, smul_eq_mul]
    ring

/-- The preparation space together with dephasing satisfies the full operational hypotheses. -/
theorem experiment : Experiment ρ T where
  valid x := x.property
  full R h := ⟨encode R h, encoded R h⟩
  step := erase_contraction
  linear := by
    intro Y
    obtain ⟨Z,s,h⟩ := symmetric_reading (erase Y)
    refine ⟨Z,s,fun x => ?_⟩
    rw [transition, trace_erase]
    exact h (ρ x) x.property
  continuous Y :=
    ((decode_continuous.comp continuous_subtype_val).matrix_mul continuous_const).matrix_trace
  binary := sharp_distance

end
end Distinctions.Observer.Witness.Example
