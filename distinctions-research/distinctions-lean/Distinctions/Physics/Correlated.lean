module

public import Distinctions.Physics.Product

@[expose] public section

/-!
# The correlated-branch counterexample, §16

We check the reduced two-qubit state directly in a Hadamard basis on F.
This changes the ordering of the Pauli coordinates to match the record
table. For E we use the two spectral blocks given in the paper. The step
identifying these blocks with the conditional states of the purification
is outside this certificate.
-/

noncomputable section
namespace Distinctions.Physics

open Matrix FiniteMatrixQuantum
open scoped Kronecker ComplexOrder

/-- Positive scaling, proved by congruence with √t I. -/
theorem psd_scale {ι : Type} [Fintype ι] [DecidableEq ι] {A : Op ι} {t : ℝ}
    (ha : A.PosSemidef) (ht : 0 ≤ t) : (t • A).PosSemidef := by
  have h := ha.conjTranspose_mul_mul_same (Real.sqrt t • (1 : Op ι))
  rw [conjTranspose_smul, conjTranspose_one, star_trivial, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_smul, Real.mul_self_sqrt ht] at h
  exact h

def signH (i : Pair) : ℝ := if i = (1, 1) then -1 else 1

/-- |Φ+⟩ rotated on F, mixed with white noise. -/
def isotropic (t : ℝ) : Op Pair :=
  t • (of fun i j => (↑(signH i * signH j / 4) : ℂ)) +
    ((1 - t) / 4) • (1 : Op Pair)

theorem isotropic_density {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Density (isotropic t) := by
  let V : Matrix Unit Pair ℂ := of fun _ j => ↑(signH j) / 2
  have hp : (of fun i j => (↑(signH i * signH j / 4) : ℂ)) = Vᴴ * V := by
    ext i j
    simp [V, mul_apply]
    ring
  constructor
  · unfold isotropic
    rw [hp]
    exact (psd_scale (posSemidef_conjTranspose_mul_self V) h0).add
      (psd_scale PosSemidef.one (by linarith))
  · simp [isotropic, trace, Fintype.sum_prod_type, Fin.sum_univ_two,
      signH, Complex.real_smul, one_apply]
    ring

set_option maxHeartbeats 1400000 in
theorem isotropic_table (t : ℝ) : Table (isotropic t) t t t := by
  intro p q
  simp [mean, trace, isotropic, signH, Fintype.sum_prod_type, Fin.sum_univ_two, mul_apply,
    spin, V3.corr, one_apply, Complex.real_smul, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem isotropic_optimum {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsGreatest (ScoreSet (isotropic t)) (2 * max 1 (Real.sqrt 2 * t)) := by
  have hr : Real.sqrt (t ^ 2 + t ^ 2) = Real.sqrt 2 * t := by
    rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq h0]
  simpa only [optimum, hr] using
    table_exact (isotropic_density h0 h1) (isotropic_table t) le_rfl le_rfl

/-- The reported flag distance from the two eigenvalue pairs of §16. -/
def flagDistance (t : ℝ) : ℝ :=
  (Real.sqrt ((1 + 3 * t) * (1 - t)) + 1 - t) / 2

/-- The accessible distance t exceeds the reported flag distance, but no
choice of binary measurements on the actual reduced state beats two. -/
theorem correlated_certificate :
    (6321 : ℝ) / 10000 < flagDistance (7 / 10) ∧
    flagDistance (7 / 10) < (6322 : ℝ) / 10000 ∧
    flagDistance (7 / 10) < (7 : ℝ) / 10 ∧
    IsGreatest (ScoreSet (isotropic (7 / 10))) 2 := by
  let r := Real.sqrt ((1 + 3 * (7 / 10)) * (1 - 7 / 10))
  have hr : r ^ 2 = (1 + 3 * (7 / 10)) * (1 - 7 / 10) := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hlo : 9642 / 10000 < r := by nlinarith
  have hhi : r < 9644 / 10000 := by nlinarith
  change (6321 : ℝ) / 10000 < (r + 1 - 7 / 10) / 2 ∧
    (r + 1 - 7 / 10) / 2 < (6322 : ℝ) / 10000 ∧
    (r + 1 - 7 / 10) / 2 < (7 : ℝ) / 10 ∧ _
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h := isotropic_optimum (show (0 : ℝ) ≤ 7 / 10 by norm_num) (by norm_num)
  have hs : Real.sqrt 2 * (7 / 10) ≤ 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rwa [max_eq_left hs, mul_one] at h

end Distinctions.Physics
