module

public import SteadyWork

@[expose] public section

/-!
# Uniform rate over the full tree of trials

The denominator at depth t is (10 n (n-1) (n-2))^t, where n=x+y.
The recursion includes waiting, degradation and backward repair.
-/
namespace Collision
open Seed
set_option maxHeartbeats 2000000

def weightTotal (n : Int) := trials 9 1 n
def waitMass (x y : Int) := weightTotal (x+y) - flips 9 1 x y
def potential (x y : Int) := sq (x-y)

theorem mass_pos {n : Int} (h : 48 ≤ n) : 0 < weightTotal n := by
  unfold weightTotal trials pairs
  exact Int.mul_pos (Int.mul_pos (by decide) (by omega)) (Int.mul_pos (by omega) (by omega))

theorem positive_rise {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 48 ≤ x+y) : 0 ≤ rise 9 1 x y := by
  have p : 0 ≤ x*(x-1) := by
    by_cases z : x = 0
    · simp [z]
    · exact Int.mul_nonneg hx (by omega)
  have r := Int.mul_nonneg (show (0:Int) ≤ 9-1 by decide) p
  unfold rise pairs
  rw [Int.mul_assoc (9-1)]
  exact Int.mul_nonneg hy (Int.add_nonneg
    (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))) r)

theorem rise_cap {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 48 ≤ x+y) :
    rise 9 1 x y ≤ 9*y*pairs (x+y) := by
  by_cases e : y = 0
  · simp [rise,e]
  have p : x*(x-1) ≤ pairs (x+y) := by
    by_cases z : x = 0
    · rw [z,Int.zero_mul]
      unfold pairs; exact Int.mul_nonneg (by omega) (by omega)
    unfold pairs
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  unfold rise
  rw [Int.mul_assoc (9-1),Int.mul_comm 9 y,Int.mul_assoc y 9]
  exact Int.mul_le_mul_of_nonneg_left (by omega) hy

theorem nonnegative_stay {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 48 ≤ x+y) : 0 ≤ waitMass x y := by
  have a := rise_cap hx hy h
  have b := rise_cap hy hx (by omega)
  rw [Int.add_comm y x] at b
  have p : 0 ≤ (x+y)*pairs (x+y) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have e : weightTotal (x+y) =
      (x+y)*pairs (x+y)+9*y*pairs (x+y)+9*x*pairs (x+y) := by
    unfold weightTotal trials pairs; renewal_poly
  unfold waitMass flips
  rw [e]
  omega

theorem one_step {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 48 ≤ x+y) :
    (x+y)*weightTotal (x+y) ≤ 40*(x+y)*count 9 1 x y work - 80*gain x y := by
  let n := x+y
  have pair_le : pairs n ≤ n*n := Int.mul_le_mul (by unfold n; omega)
    (by unfold n; omega) (by unfold n; omega) (by unfold n; omega)
  have upper := Int.mul_le_mul_of_nonneg_left pair_le (sq_nn n)
  have eq : n*weightTotal n = 10*(sq n*pairs n) := by
    unfold weightTotal trials pairs sq; renewal_poly
  have low := positive_work x y hx hy h
  change n*weightTotal n ≤ 40*n*count 9 1 x y work - 80*gain x y
  rw [eq,Int.mul_assoc 40]
  have m : sq n*(n*n) = (x+y)*(x+y)*(x+y)*(x+y) := by unfold sq n; ac_rfl
  rw [m] at upper
  unfold n at *
  omega

def cumulative : Nat → Int → Int → Int
  | 0, _, _ => 0
  | t+1, x, y =>
    count 9 1 x y work * weightTotal (x+y)^t +
    rise 9 1 x y * cumulative t (x+1) (y-1) +
    rise 9 1 y x * cumulative t (x-1) (y+1) +
    waitMass x y * cumulative t x y

/-- Lower bounds propagate through a single branching of the tree. -/
theorem branch (n t z d a b w u v c f i j k : Int)
    (mass : w = z-(a+b)) (hd : 0 ≤ d)
    (source : n*z ≤ 40*n*f - 20*(a*(i-k)+b*(j-k)))
    (p : a*((n*t-20*i)*d) ≤ a*(40*n*u))
    (q : b*((n*t-20*j)*d) ≤ b*(40*n*v))
    (r : w*((n*t-20*k)*d) ≤ w*(40*n*c)) :
    (n*(t+1)-20*k)*(d*z) ≤ 40*n*(f*d+a*u+b*v+w*c) := by
  have src := Int.mul_le_mul_of_nonneg_right source hd
  have eq : 40*n*(f*d+a*u+b*v+w*c) - (n*(t+1)-20*k)*(d*z) =
      ((40*n*f - 20*(a*(i-k)+b*(j-k)))*d - n*z*d) +
      (a*(40*n*u) - a*((n*t-20*i)*d)) +
      (b*(40*n*v) - b*((n*t-20*j)*d)) +
      (w*(40*n*c) - w*((n*t-20*k)*d)) := by
    rw [mass]; renewal_poly
  omega

theorem all_trials (t : Nat) {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 48 ≤ x+y) :
    ((x+y)*(t:Int)-20*potential x y)*weightTotal (x+y)^t ≤
      40*(x+y)*cumulative t x y := by
  induction t generalizing x y with
  | zero =>
    have p := sq_nn (x-y)
    simp [potential,cumulative]
    omega
  | succ t ih =>
    rw [cumulative,Int.natCast_succ,Int.pow_succ]
    apply branch (i := potential (x+1) (y-1)) (j := potential (x-1) (y+1))
    · rfl
    · exact Int.pow_nonneg (Int.le_of_lt (mass_pos h))
    · have e := potential_delta x y
      have l := one_step hx hy h
      unfold potential
      rw [show x+1-(y-1) = x-y+2 by omega,show x-1-(y+1) = x-y-2 by omega,e]
      omega
    · by_cases b : y = 0
      · simp [rise,b]
      have p := ih (x := x+1) (y := y-1) (by omega) (by omega) (by omega)
      rw [show x+1+(y-1) = x+y by omega] at p
      exact Int.mul_le_mul_of_nonneg_left p (positive_rise hx hy h)
    · by_cases b : x = 0
      · simp [rise,b]
      have p := ih (x := x-1) (y := y+1) (by omega) (by omega) (by omega)
      rw [show x-1+(y+1) = x+y by omega] at p
      exact Int.mul_le_mul_of_nonneg_left p (positive_rise hy hx (by omega))
    · exact Int.mul_le_mul_of_nonneg_left (ih hx hy h) (nonnegative_stay hx hy h)

end Collision
