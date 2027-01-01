module

public import Recharge
public import WorkRate

@[expose] public section

/-!
# Charging a target on earlier contacts

All weights below are integer scales. The local comparison bounds
are exact. The final stationary calculation takes a relative entropy
inequality as a separate numerical hypothesis. Its probabilistic
derivation is in the research note.
-/
namespace Collision.Bank
open Seed

def move (l r s u : Bool) : Int := posStep l r s u - negStep l r s u

/-- Twice N times the cost adjusted for the shift of the potential. -/
def score (n z : Int) (l r s u : Bool) :=
  2*n*work l r s u - (sq (z + 2*move l r s u) - sq z)

theorem same_target (l r s : Bool) :
    let a := move l r s true
    let b := move l r s false
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  decide +revert

theorem score_sensitivity (n z : Int) (l r s : Bool)
    (valid : if s then -n + 2 ≤ z ∧ z ≤ n else -n ≤ z ∧ z ≤ n-2) :
    -6*n ≤ score n z l r s true - score n z l r s false ∧
     score n z l r s true - score n z l r s false ≤ 6*n := by
  have a : ∀ e : Int, sq (z+2*e)-sq z = 4*z*e+4*e*e := by
    intro e; unfold sq; renewal_poly
  unfold score
  rw [a,a]
  cases l <;> cases r <;> cases s <;>
    simp [move,posStep,negStep,contact,write,work,flow,burn] at valid ⊢ <;> omega

/-- Compare the score when the actual stored cell has spent probability
d/w with the benchmark law 1/10. The right side is 10w times the
loss in scaled score, with e a bound on |10d-w|. -/
theorem comparison (n z d w e : Int) (l r s : Bool)
    (valid : if s then -n + 2 ≤ z ∧ z ≤ n else -n ≤ z ∧ z ≤ n-2)
    (small : -e ≤ 10*d-w ∧ 10*d-w ≤ e) :
    let a := score n z l r s false
    let b := score n z l r s true
    w*(9*a+b) - 10*((w-d)*a+d*b) ≤ 6*n*e := by
  dsimp only
  obtain ⟨lo,hi⟩ := score_sensitivity n z l r s valid
  let x := score n z l r s true
  let y := score n z l r s false
  have eq : w*(9*y+x)-10*((w-d)*y+d*x) = (w-10*d)*(x-y) := by
    exact (by intro u v; renewal_poly : ∀ u v : Int, w*(9*v+u)-10*((w-d)*v+d*u) =
      (w-10*d)*(u-v)) x y
  rw [eq]
  have h : 0 ≤ 6*n := by omega
  by_cases p : 0 ≤ w-10*d
  · rw [Int.mul_comm (6*n)]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hi p)
      (Int.mul_le_mul_of_nonneg_right (by omega) h)
  · rw [← Int.neg_mul_neg,Int.mul_comm (6*n)]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
      (show -(x-y) ≤ 6*n by unfold x y; omega) (by omega))
      (Int.mul_le_mul_of_nonneg_right (by omega) h)

/-- Suppose j/d is the stationary work and e/d the mean absolute
departure from a spent probability of 1/10, given the reports.
The relative entropy argument gives 4(e/d)^2 ≤ log(9) j/d.
The theorem uses log(9) < 11/5. -/
theorem stationary_floor (j e d : Int) (pos : 0 < d)
    (comparison_bound : d ≤ 40*(j+3*e))
    (entropy_bound : 20*e*e ≤ 11*j*d) : d < 8000*j := by
  apply Classical.byContradiction
  intro h
  have k : 199*d ≤ 24000*e := by omega
  have sqk := Int.mul_self_le_mul_self (show 0 ≤ 199*d by omega) k
  have cross := Int.mul_le_mul_of_nonneg_right (show 8000*j ≤ d by omega)
    (Int.le_of_lt pos)
  have p := Int.mul_pos pos pos
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at sqk cross entropy_bound
  simp only [← Int.mul_assoc] at sqk cross entropy_bound
  omega

end Collision.Bank
