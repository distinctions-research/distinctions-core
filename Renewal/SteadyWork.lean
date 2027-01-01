module

public import RenewalLaw

@[expose] public section

/-!
# A uniform positive rate with nine fresh cells to one spent in law

No initial orientation, waiting period or successful future is selected.
The potential is (x−y)². One update changes its conditional expectation
by 4 times the drift of (x−y) in units of a single positive report,
including the second moment contribution from flips.
-/
namespace Collision
open Seed
set_option maxHeartbeats 4000000

def gain (x y : Int) := (x-y)*drift 9 1 x y + flips 9 1 x y

theorem potential_delta (x y : Int) :
    rise 9 1 x y*(sq (x-y+2) - sq (x-y)) +
    rise 9 1 y x*(sq (x-y-2) - sq (x-y)) = 4*gain x y := by
  unfold sq gain drift flips
  generalize rise 9 1 x y = u
  generalize rise 9 1 y x = d
  renewal_poly

def slack (n v : Int) :=
  n*n*n*n - 12*n*n*v + 64*v*v - 5*n*n*n - 16*n*v + 8*n*n - 4*n + 16*v

theorem polynomial (x y : Int) :
    (x+y)*count 9 1 x y work - 2*gain x y = slack (x+y) (x*y) := by
  rw [dissipation]
  unfold gain flips
  rw [feedback]
  unfold rise pairs slack
  renewal_poly

theorem lower_slack (n v : Int) (large : 48 ≤ n) (nonneg : 0 ≤ v) (cap : 4*v ≤ n*n) :
    n*n*n*n ≤ 4*slack n v := by
  have k := sq_nn (32*v-3*n*n)
  have e : sq (32*v-3*n*n) = 1024*v*v-192*n*n*v+9*n*n*n*n := by
    unfold sq; renewal_poly
  rw [e] at k
  have c := Int.mul_le_mul_of_nonneg_left cap (show 0 ≤ n by omega)
  have d := Int.mul_le_mul_of_nonneg_left large (show 0 ≤ n*n*n by
    exact Int.mul_nonneg (sq_nn _) (by omega))
  have z := Int.mul_le_mul_of_nonneg_left large (show 0 ≤ n by omega)
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at c d z
  simp only [← Int.mul_assoc] at c d z
  unfold slack
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at k ⊢
  simp only [← Int.mul_assoc] at k ⊢
  omega

theorem positive_work (x y : Int) (px : 0 ≤ x) (py : 0 ≤ y) (large : 48 ≤ x+y) :
    (x+y)*(x+y)*(x+y)*(x+y) ≤ 4*((x+y)*count 9 1 x y work - 2*gain x y) := by
  rw [polynomial]
  apply lower_slack _ _ large (Int.mul_nonneg px py)
  have h : (x+y)*(x+y) - 4*(x*y) = sq (x-y) := by unfold sq; renewal_poly
  have p := sq_nn (x-y)
  omega

end Collision
