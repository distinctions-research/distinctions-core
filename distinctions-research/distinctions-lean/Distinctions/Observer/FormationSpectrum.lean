module

public import Distinctions.Observer.Formation

@[expose] public section

/-!
# Two spectral bases and the cost of a small drop

The overlap table consists of squared moduli. Only row and column sums,
positivity and diagonal tests of the quadratic form comparison are used.
The fidelity estimate from recovery is an input to the final theorem.
-/

noncomputable section
namespace Distinctions.Observer.Formation

open Real Finset
open Distinctions.FiniteProbInfo

/-- Overlaps of two orthonormal bases, or any doubly stochastic matrix. -/
structure Overlap (I J : Type*) [Fintype I] [Fintype J] where
  w : I → J → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  row : ∀ i, ∑ j, w i j = 1
  col : ∀ j, ∑ i, w i j = 1

namespace Overlap

variable {I J : Type*} [Fintype I] [Fintype J]
    (U : Overlap I J) (L : Law I) (R : Law J) {K : ℝ}

/-- Sample the first spectrum and read the second basis. -/
def left : Law (I × J) where
  mass a := L.mass a.1 * U.w a.1 a.2
  nonneg a := mul_nonneg (L.nonneg a.1) (U.nonneg _ _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, U.row, mul_one, L.total]

/-- Sample the second spectrum and read the first basis. -/
def right : Law (I × J) where
  mass a := R.mass a.2 * U.w a.1 a.2
  nonneg a := mul_nonneg (R.nonneg a.2) (U.nonneg _ _)
  total := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← mul_sum, U.col, mul_one, R.total]

/-- For a first-basis vector i, multiply its second-basis coordinates
by arbitrary real values t. Compare just the i contribution of the first
quadratic form with K times the full second form on this vector. -/
def Dominated (K : ℝ) : Prop :=
  ∀ i (t : J → ℝ), L.mass i * (∑ j, U.w i j * t j)^2 ≤
    K * ∑ j, R.mass j * U.w i j * (t j)^2

theorem supported (h : U.Dominated L R K) :
    (U.left L).Supported (U.right R) := by
  classical
  rintro ⟨i,j⟩ hp
  change 0 < L.mass i * U.w i j at hp
  change 0 < R.mass j * U.w i j
  have hw := pos_of_mul_pos_right hp (L.nonneg i)
  apply mul_pos _ hw
  by_contra! hz
  have he := h i (fun k => if k = j then 1 else 0)
  simp [ite_pow, ← (R.nonneg j).antisymm hz] at he
  exact (not_le_of_gt (mul_pos hp hw)) (by simpa [mul_assoc, sq] using he)

private theorem inverse_test (h : U.Dominated L R K) (i : I) :
    L.mass i * (∑ j, U.w i j / R.mass j) ≤ K ∨ (∑ j, U.w i j / R.mass j) = 0 := by
  have he := h i (fun j => (R.mass j)⁻¹)
  have ht (j : J) : R.mass j * U.w i j * ((R.mass j)⁻¹)^2 = U.w i j / R.mass j := by
    by_cases hz : R.mass j = 0
    · simp [hz]
    field_simp
    ring
  simp only [ht, ← div_eq_mul_inv] at he
  have hn : 0 ≤ ∑ j, U.w i j / R.mass j :=
    sum_nonneg fun j _ => div_nonneg (U.nonneg i j) (R.nonneg j)
  rcases hn.eq_or_lt with hz | hp
  · exact Or.inr hz.symm
  rw [sq, ← mul_assoc] at he
  exact Or.inl (le_of_mul_le_mul_right he hp)

/-- A finite inverse test in the second basis proves the needed
second moment, including when either spectrum has a kernel. -/
theorem moment_le (h : U.Dominated L R K) (hK : 0 ≤ K) :
    moment (U.left L) (U.right R) ≤ K := by
  rw [moment, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, L.mass i * K := by
      apply sum_le_sum
      intro i _
      have hm (j : J) : (L.mass i * U.w i j)^2 / (R.mass j * U.w i j) =
          L.mass i * (L.mass i * (U.w i j / R.mass j)) := by
        by_cases hw : U.w i j = 0
        · simp [hw]
        by_cases hr : R.mass j = 0
        · simp [hr]
        field_simp
        ring
      simp only [left, right, hm, ← mul_sum]
      rcases U.inverse_test L R h i with hl | hz
      · exact mul_le_mul_of_nonneg_left hl (L.nonneg i)
      rw [hz, mul_zero, mul_zero]
      exact mul_nonneg (L.nonneg i) hK
    _ = K := by rw [← sum_mul, L.total, one_mul]


/-- Relative entropy expressed in the two spectral bases. -/
def entropy : ℝ :=
  ∑ i, ∑ j, L.mass i * U.w i j * (log (L.mass i) - log (R.mass j))

theorem kl_eq (h : U.Dominated L R K) :
    (U.left L).kl (U.right R) (U.supported L R h) = U.entropy L R := by
  rw [Law.kl, Fintype.sum_prod_type, entropy]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [left, right]
  rcases (U.nonneg i j).eq_or_lt with hw | hw
  · simp [← hw]
  rcases (L.nonneg i).eq_or_lt with hl | hl
  · simp [← hl]
  have hr : 0 < R.mass j * U.w i j := U.supported L R h (i,j) (mul_pos hl hw)
  rw [mul_div_mul_right _ _ hw.ne', log_div hl.ne'
    (pos_of_mul_pos_left hr hw.le).ne']

/-- The overlap of the two positive square roots. -/
def affinity : ℝ := ∑ i, ∑ j, √(L.mass i) * √(R.mass j) * U.w i j

theorem loss_eq :
    loss (U.left L) (U.right R) = 2 * (1 - U.affinity L R) := by
  let P := U.left L
  let Q := U.right R
  have he (a : I × J) : (√(P.mass a) - √(Q.mass a))^2 =
      P.mass a + Q.mass a - 2 * (√(L.mass a.1) * √(R.mass a.2) * U.w a.1 a.2) := by
    have hv : √(P.mass a) * √(Q.mass a) =
        √(L.mass a.1) * √(R.mass a.2) * U.w a.1 a.2 := by
      simp only [P,Q,left,right,sqrt_mul (L.nonneg _), sqrt_mul (R.nonneg _)]
      rw [mul_mul_mul_comm, ← sq, sq_sqrt (U.nonneg _ _)]
    rw [← hv, sub_sq, sq_sqrt (P.nonneg _), sq_sqrt (Q.nonneg _)]
    ring
  change loss P Q = _
  unfold loss affinity
  simp only [he, sum_sub_distrib, sum_add_distrib, P.total, Q.total, ← mul_sum]
  rw [Fintype.sum_prod_type]
  ring

/-- Quantitative one-visit rigidity from a fidelity estimate.
Here F is root fidelity. The overlap and recovery estimates are explicit. -/
theorem rigidity_bound {F C g d : ℝ} (h : U.Dominated L R (d^2))
    (ha : F^2 ≤ U.affinity L R) (hf : 1 - F ≤ C*g) :
    U.entropy L R ≤ 4*C*g * (2 + log (1 + (1+d^2)/(4*C*g))) := by
  have hl : loss (U.left L) (U.right R) ≤ 4*C*g := by
    rw [loss_eq]
    nlinarith only [ha, hf, sq_nonneg (1-F)]
  have hn : 0 ≤ loss (U.left L) (U.right R) := sum_nonneg fun _ _ => sq_nonneg _
  rw [← U.kl_eq L R h]
  exact (envelope _ _ (U.supported L R h) hl
    (add_le_add_left (U.moment_le L R h (sq_nonneg _)) _)).bound
    (by positivity) (hn.trans hl)

end Overlap
end Distinctions.Observer.Formation
