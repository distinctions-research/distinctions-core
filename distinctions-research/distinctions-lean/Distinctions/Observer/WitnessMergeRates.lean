module

public import Distinctions.Observer.WitnessMergeCompiler
public import Distinctions.Observer.WitnessMergeFloor

@[expose] public section

/-!
# Observable disagreement and preparation cost

Count the actual sites with nonzero public discrepancy. A law may release
protection outside the chosen ensemble. Even in that case a low error on
three dates requires paying for the launch distribution.
-/

noncomputable section
namespace Distinctions.Observer.WitnessMerge.Shield
open Finset Real Seven

variable {I : Type} {b : ℕ} (L : Law I b)

def Spared (x : I → Input b) : Prop :=
  ∀ n i j, x i j = 0 → (run L n x i j).1 = 0

def count (n : ℕ) (x : I → Input b) (i : I) : ℝ :=
  ∑ j, if (run L n x i j).1 ≠ 0 then (1:ℝ) else 0

theorem positive (n : ℕ) (x : I → Input b) (i : I) : 0 ≤ count L n x i :=
  sum_nonneg fun j _ => by split <;> norm_num

theorem single (n : ℕ) (x : I → Input b) (i : I) (j : Fin b)
    (fail : (run L n x i j).1 ≠ 0) : 1 ≤ count L n x i := by
  let f (k : Fin b) := if (run L n x i k).1 ≠ 0 then (1:ℝ) else 0
  have h := single_le_sum (f:=f) (s:=univ)
    (fun _ _ => by unfold f; split <;> norm_num) (mem_univ j)
  exact (show (1:ℝ) = f j from (if_pos fail).symm).trans_le h

theorem window (n : ℕ) (x : I → Input b) (i : I) (safe : Spared L x) :
    bill L n x i ≤ count L n x i + count L (n+1) x i + count L (n+2) x i := by
  have ns : ¬ spilled L (n+1) x i := by
    rintro ⟨e,t,_,j,h,fail⟩
    exact fail (safe t i j (by simp [e,isolated,h]))
  have p := positive L n x i
  have q := positive L (n+1) x i
  have r := positive L (n+2) x i
  unfold bill
  rw [if_neg ns,add_zero]
  split
  · rename_i h
    rcases h with ⟨j,a|a|a⟩
    · linarith [single L n x i j a]
    · linarith [single L (n+1) x i j a]
    · linarith [single L (n+2) x i j a]
  · linarith

variable [Fintype I] [DecidableEq I]

def publicCount (p : (I → Input b) → ℝ) (n : ℕ) : ℝ :=
  ∑ x, p x * ∑ i, count L n x i

/-- Divide by six times 4^b and by the input and block counts. The
result compares a constant with preparation cost per block and the
expected number of public disagreements per block over three dates. -/
theorem service (p : (I → Input b) → ℝ) (pn : ∀ x, 0 ≤ p x)
    (total : ∑ x, p x = Fintype.card (I → Input b))
    (protect : ∀ x, 0 < p x → Spared L x) (n : ℕ) :
    (Fintype.card I : ℝ) * Fintype.card (I → Input b) ≤
      6 * 4^b * (Price.cost p + log (2 * 28^b) *
        (publicCount L p n + publicCount L p (n+1) + publicCount L p (n+2))) := by
  have each (x : I → Input b) : p x * (∑ i, bill L n x i) ≤
      p x * (∑ i, count L n x i) + p x * (∑ i, count L (n+1) x i) +
      p x * (∑ i, count L (n+2) x i) := by
    rcases (pn x).eq_or_lt with hx|hx
    · simp [←hx]
    rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => window L n x i (protect x hx)) hx.le
  have h := sum_le_sum (s := univ) fun x _ => each x
  rw [sum_add_distrib,sum_add_distrib] at h
  have hm : 1 ≤ (28:ℝ)^b := one_le_pow₀ (by norm_num)
  exact (preparation L n p pn total).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h
        (log_nonneg (show (1:ℝ) ≤ 2 * 28^b by linarith))))
      (by positivity))

/-- In particular every seven-letter compiler with a local inverse
obeys the preparation versus service inequality. -/
theorem compiled (G : Gates (I × Fin b)) (R : Readback G)
    (p : (I → Input b) → ℝ) (pn : ∀ x, 0 ≤ p x)
    (total : ∑ x, p x = Fintype.card (I → Input b)) (n : ℕ) :
    let C := publicCount (compiler G R) p
    (Fintype.card I : ℝ) * Fintype.card (I → Input b) ≤
      6 * 4^b * (Price.cost p + log (2 * 28^b) * (C n + C (n+1) + C (n+2))) :=
  service (compiler G R) p pn total (fun x _ t i j => protects G R t x i j) n

end Distinctions.Observer.WitnessMerge.Shield
