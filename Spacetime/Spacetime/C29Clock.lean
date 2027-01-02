module

public import Std

@[expose] public section

namespace Distinctions.C29.Clock

-- Chain characteristic polynomial, with squared couplings.
def poly (a b c x : Rat) := x*(x*(x-c)-b)-a*(x-c)

theorem optimal_spectrum (x : Rat) :
    poly 21 40 3 x = (x+7)*(x-1)*(x-9) := by
  unfold poly
  grind

theorem tuned (a b c : Rat) (h : ∀ x, poly a b c x = (x+7)*(x-1)*(x-9)) :
    a = 21 ∧ b = 40 ∧ c = 3 := by
  have u := h 0
  have v := h 1
  have w := h 2
  unfold poly at *
  grind

-- Three bright modes after applying the membership predicate zero, one
-- and two times, with projection to the bright subspace each time.
def moment0 (r h l : Rat) := r+h+l
def moment1 (h l : Rat) := 2*h/3 + l/3
def moment2 (h l : Rat) := 4*h/9 + l/9
theorem extract (r h l : Rat) :
    let x := moment0 r h l
    let y := moment1 h l
    let z := moment2 h l
    (2*x - 9*y + 9*z = 2*r) ∧ (9*z - 3*y = 2*h) ∧ (6*y - 9*z = l) := by
  simp only [moment0,moment1,moment2]
  grind

-- Use integers scaled by 1024 for the level probabilities.
def free (z : Rat) := (21 + 11*z)^2 + 16*(1-z^2)
def hub (z : Rat) := 21*((z-1)^2+16*(1-z^2))
def leaf (z : Rat) := 210*(z-1)^2
def seen (z : Rat) := 77-42*z-35*z^2

theorem normalized (z : Rat) :
    free z + hub z + leaf z = 1024 := by
  unfold free hub leaf
  grind

theorem seen_prob (z : Rat) :
    2*hub z + leaf z = 12*seen z := by
  unfold hub leaf seen
  grind

theorem midpoint :
    free (-1) = 100 ∧ hub (-1) = 84 ∧ leaf (-1) = 840 ∧ seen (-1) = 84 := by
  unfold free hub leaf seen
  grind

theorem hazard (z : Rat) :
    seen z*(256-seen z) =
    13783 - 4284*z - 5334*z^2 - 2940*z^3 - 1225*z^4 := by
  unfold seen
  grind

theorem average :
    ((13783 - 5334/2 - 1225*(3/8))/32768 : Rat) = 85253/262144 := by grind

theorem delay :
    (2*(21/64)*(1-21/64) : Rat) = 903/2048 := by grind

-- Finite telescoping identity for survival masses.
def sum (f : Nat → Rat) : Nat → Rat
 | 0 => 0
 | k + 1 => sum f k + f k

theorem telescope (s v : Nat → Rat) (h : ∀ k, s k = v k - v (k+1)) (m : Nat) :
    sum s m = v 0 - v m := by
  induction m with
  | zero => rw [sum]; grind
  | succ k ih => rw [sum, ih, h k]; grind

theorem conditional (e d a : Rat)
    (h : d = (1-903*e/2048) + 903*e/2048*a) :
    903*e*(a-1)=2048*(d-1) := by grind

-- Turnover of two lanes. The hitting-time equations pin down the mean.
theorem turnover (u v w : Rat) (h : w=1+u)
    (i : 9*(u-v)=w) (j : v=9+4*(u-v)) : w=45/2 := by grind

#print axioms optimal_spectrum
#print axioms tuned
#print axioms extract
#print axioms normalized
#print axioms seen_prob
#print axioms midpoint
#print axioms hazard
#print axioms average
#print axioms delay
#print axioms telescope
#print axioms conditional
#print axioms turnover

end Distinctions.C29.Clock
