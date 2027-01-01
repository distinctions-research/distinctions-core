module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Joint correction with one missing record per block

After the fixed phase correction the one-block error law is a
mixture of identity and the two single sign changes. We work on
the four-dimensional sector code, with normalized diagonal vectors.
The independent product law is input here.
-/

noncomputable section
namespace Distinctions.Observer.ReturnRoom.Errors
open scoped ComplexConjugate InnerProductSpace

abbrev Fault := Option Bool
abbrev Letter := Bool × Bool

def weight : Fault → ℝ
  | none => 1 / 2
  | some _ => 1 / 4

def entry (s : Fault) (x : Letter) : ℂ :=
  match s with
  | none => 1 / 2
  | some false => if x.1 then -(1 / 2) else 1 / 2
  | some true => if x.2 then -(1 / 2) else 1 / 2

theorem local_orthogonal (s t : Fault) :
    ∑ x, entry t x * conj (entry s x) = if s = t then 1 else 0 := by
  have two : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one]
  rcases s with _ | ⟨_ | _⟩ <;> rcases t with _ | ⟨_ | _⟩ <;>
    simp [Fintype.sum_prod_type, Fintype.sum_bool, entry, two] <;> norm_num

abbrev Faults (k : ℕ) := Fin k → Fault
abbrev Code (k : ℕ) := Fin k → Letter
abbrev Diagonal (k : ℕ) := EuclideanSpace ℂ (Code k)

variable {k : ℕ}

def error (s : Faults k) : Diagonal k :=
  (WithLp.equiv 2 (Code k → ℂ)).symm (fun x => ∏ i, entry (s i) (x i))

theorem orthogonal (k : ℕ) : Orthonormal ℂ (error (k:=k)) := by
  rw [orthonormal_iff_ite]
  intro s t
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  change (∑ x : Code k, (∏ i, entry (t i) (x i)) * conj (∏ i, entry (s i) (x i))) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => entry (t i) x * conj (entry (s i) x))]
  simp_rw [local_orthogonal]
  by_cases e : s = t
  · subst t; simp
  · rw [if_neg e]
    obtain ⟨i, ne⟩ := Function.ne_iff.mp e
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg ne)

def probability (s : Faults k) : ℝ := ∏ i, weight (s i)

theorem maximum (s : Faults k) : probability s ≤ (1 / 2 : ℝ)^k := by
  calc
    _ ≤ ∏ _ : Fin k, (1 / 2 : ℝ) := by
      apply Finset.prod_le_prod
      · intro i _
        cases s i <;> norm_num [weight]
      · intro i _
        cases s i <;> norm_num [weight]
    _ = _ := by simp

theorem peak (k : ℕ) : probability (k:=k) (fun _ => none) = (1 / 2 : ℝ)^k := by
  simp [probability, weight]

/-- Each decoder branch contributes its projected diagonal divided by
the square root of the code dimension. Off-diagonal matrix entries do
not appear in the trace against a diagonal error. -/
def score {R : Type*} [Fintype R] (a : R → Diagonal k) : ℝ :=
  ∑ r, ∑ s, probability s * ‖inner (𝕜:=ℂ) (error s) (a r)‖^2

theorem joint_bound {R : Type*} [Fintype R] (a : R → Diagonal k)
    (budget : ∑ r, ‖a r‖^2 ≤ 1) :
    score a ≤ (1 / 2 : ℝ)^k := by
  have pos : 0 ≤ (1 / 2 : ℝ)^k := pow_nonneg (by norm_num) _
  calc
    _ ≤ ∑ r, (1 / 2 : ℝ)^k * ‖a r‖^2 := by
      apply Finset.sum_le_sum
      intro r _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Orthonormal.sum_inner_products_le (s:=Finset.univ) (a r) (orthogonal k)) pos)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (maximum s) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right pos budget

theorem identity_attains (k : ℕ) :
    let a : Unit → Diagonal k := fun _ => error (fun _ => none)
    (∑ r, ‖a r‖^2 = 1) ∧ score a = (1 / 2 : ℝ)^k := by
  have norm := (orthogonal k).norm_eq_one
  constructor
  · simp [norm]
  · simp only [score, orthonormal_iff_ite.mp (orthogonal k)]
    simp [apply_ite (fun z : ℂ => ‖z‖), peak]

end Distinctions.Observer.ReturnRoom.Errors

